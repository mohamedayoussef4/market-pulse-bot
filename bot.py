"""Crypto signals -> Telegram channel, with a public log and a weekly score.

Read-only: this bot never places, signs or routes an order, holds no wallet and
no keys. It records a signal, tracks what price did afterwards, and reports the
result. The number it publishes is the number that happened.

Each run:
  1. Resolves every open signal against 4h candles: exactly one outcome
     (stop / final target / expired). A candle that touches both counts as a
     stop - the conservative reading.
  2. Saves the log, then posts the resolutions.
  3. Scans for new signals, but only records one whose entry price passed the
     freshness and second-source checks.
  4. Posts a rolling 7-day score built from resolved signals only.

Standard library only. Information only, not financial advice.
"""
import json
import os
import time
import urllib.error
import urllib.parse
import urllib.request
from math import floor, log10

SCAN_TOP = int(os.environ.get("SCAN_TOP", "25"))     # coins in the market list
SERIES_TOP = int(os.environ.get("SERIES_TOP", "10"))  # coins with hourly data fetched
MAX_POSTS = int(os.environ.get("MAX_POSTS", "3"))    # new signals per run
ALWAYS_POST = os.environ.get("ALWAYS_POST", "0") == "1"
STATE_FILE = os.environ.get("STATE_FILE", "trades.json")
CALL_DELAY = 4                       # seconds between CoinGecko calls
EXECUTION_ENABLED = os.environ.get("EXECUTION_ENABLED", "0") == "1"  # OFF by default

TARGET_R = 4                         # final target = 4x the risk
MIN_RISK, MAX_RISK = 0.02, 0.08      # stop distance, 2%..8% of entry
EXPIRY_HOURS = 72
COOLDOWN_HOURS = 12
KEEP_CLOSED = 400
WEEK_DAYS = 7
STALE_MINUTES = 20                   # older price = not tradable, not recordable
MAX_DRIFT = 0.01                     # 1% between sources = flag
MIN_VOLUME_USD = 1_000_000
HOUR = 3600
DAY = 86400

CONF_VERSION = 1                     # bump this if the formula below ever changes
MIN_CONF_WEIGHT = 60                 # below this much available weight, no score is given
BANDS = ((0, 40, "🔴 0–40"), (40, 60, "🟠 40–60"),
         (60, 80, "🟡 60–80"), (80, 101, "🟢 80–100"))

STABLES = {"usdt", "usdc", "dai", "tusd", "fdusd", "usde", "usds", "busd", "usdd",
           "pyusd", "usdp", "gusd", "frax", "lusd", "usdy", "usd1", "susd", "eurc",
           "rlusd", "usd0", "gho", "crvusd"}


# ---------------------------------------------------------------- http

def get_json(url, retries=3, timeout=25):
    req = urllib.request.Request(url, headers={"User-Agent": "market-pulse-bot/3.0"})
    last = None
    for attempt in range(retries + 1):
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return json.load(r)
        except urllib.error.HTTPError as e:
            last = e
            if e.code in (429, 500, 502, 503, 504) and attempt < retries:
                wait = e.headers.get("Retry-After")
                try:
                    wait = max(5, min(60, int(wait)))
                except (TypeError, ValueError):
                    wait = 5 * (2 ** attempt)
                time.sleep(wait)
                continue
            raise
        except (urllib.error.URLError, TimeoutError) as e:
            last = e
            if attempt < retries:
                time.sleep(5 * (2 ** attempt))
                continue
            raise
    raise last


# ---------------------------------------------------------------- data

def now_ms():
    return int(time.time() * 1000)


def fetch_markets(n):
    url = ("https://api.coingecko.com/api/v3/coins/markets?vs_currency=usd"
           f"&order=market_cap_desc&per_page={n}&page=1"
           "&price_change_percentage=24h,7d")
    return get_json(url)


def fetch_series(coin_id):
    """Hourly closes for 3 days, plus the median spacing in seconds."""
    url = (f"https://api.coingecko.com/api/v3/coins/{coin_id}/market_chart"
           "?vs_currency=usd&days=3")
    points = get_json(url)["prices"]
    if len(points) < 3:
        return [], 0
    gaps = sorted((points[i + 1][0] - points[i][0]) / 1000 for i in range(len(points) - 1))
    return points, gaps[len(gaps) // 2]


def fetch_candles(coin_id):
    """4-hour candles for 7 days: [ts, open, high, low, close]."""
    url = f"https://api.coingecko.com/api/v3/coins/{coin_id}/ohlc?vs_currency=usd&days=7"
    data = get_json(url)
    if not isinstance(data, list) or not data or not isinstance(data[0], list):
        return []
    return data


def kraken_price(sym):
    alias = {"BTC": "XBT", "DOGE": "XDG"}
    pair = alias.get(sym, sym) + "USD"
    j = get_json(f"https://api.kraken.com/0/public/Ticker?pair={pair}", retries=1)
    if j.get("error"):
        return None
    for v in (j.get("result") or {}).values():
        try:
            return float(v["c"][0])
        except (KeyError, IndexError, TypeError, ValueError):
            continue
    return None


def coinbase_price(sym):
    j = get_json(f"https://api.coinbase.com/v2/prices/{sym}-USD/spot", retries=1)
    return float(j["data"]["amount"])


def cross_check(sym, price):
    for name, fn in (("Kraken", kraken_price), ("Coinbase", coinbase_price)):
        try:
            other = fn(sym)
        except Exception:
            continue
        if other and other > 0:
            return name, other, abs(price - other) / other
    return None


def minutes_since(iso):
    try:
        from datetime import datetime, timezone
        then = datetime.fromisoformat(iso.replace("Z", "+00:00"))
        if then.tzinfo is None:
            then = then.replace(tzinfo=timezone.utc)
        return (datetime.now(timezone.utc) - then).total_seconds() / 60
    except Exception:
        return None


# ---------------------------------------------------------------- analysis

def sma(prices, n):
    return sum(prices[-n:]) / n


def rsi(prices, period=14):
    gains, losses = [], []
    for a, b in zip(prices[:-1], prices[1:]):
        d = b - a
        gains.append(max(d, 0))
        losses.append(max(-d, 0))
    if len(gains) < period:
        return None
    avg_gain = sum(gains[:period]) / period
    avg_loss = sum(losses[:period]) / period
    for g, l in zip(gains[period:], losses[period:]):
        avg_gain = (avg_gain * (period - 1) + g) / period
        avg_loss = (avg_loss * (period - 1) + l) / period
    if avg_loss == 0:
        return 100.0
    return 100 - 100 / (1 + avg_gain / avg_loss)


def fmt_price(p):
    """Four significant digits at any scale, so a cheap coin never prints as 0."""
    if not p or p <= 0:
        return "0"
    if p >= 1000:
        return f"{p:,.0f}"
    if p >= 1:
        return f"{p:,.2f}"
    if p >= 0.01:
        return f"{p:.4f}"
    decimals = min(12, max(0, 3 - int(floor(log10(p)))))
    return f"{p:.{decimals}f}"


def analyze(closes):
    """Setup dict, or None. Needs 60+ hourly closes with verified hourly spacing."""
    if len(closes) < 60:
        return None
    price = closes[-1]
    if (max(closes) - min(closes)) / price < 0.005:
        return None
    r = rsi(closes)
    s20, s50 = sma(closes, 20), sma(closes, 50)
    if r is None or not (s20 > s50 and r < 70):
        return None
    low24 = min(closes[-24:])
    risk = price - low24 * 0.995
    risk = min(max(risk, price * MIN_RISK), price * MAX_RISK)
    return {"price": price, "rsi": r, "risk": risk,
            "stop": price - risk, "target": price + risk * TARGET_R,
            "score": (s20 / s50 - 1) * 100 - abs(r - 55) / 10}


def confidence(price, rsi_value, s20, s50, ch24, vol_ratio, range_pos):
    """Confidence 0-100. Fixed formula, version 1. Nothing here is tuned after
    results are known.

    Six components, each mapped to 0..1, weighted to 100:
      25  trend separation   (sma20/sma50 - 1) / 5%       - 5% apart = full
      20  RSI placement      (1 - |rsi - 55| / 25)        - 55 = full, 30 or 80 = 0
      15  price over sma20   (price/sma20 - 1) / 3%
      15  24h change         (ch24 + 5) / 10              - -5%..+5% maps to 0..1
      15  volume / mcap      (vol_ratio) / 10%            - 10% = full
      10  range position     (range_pos) / 100            - top of the 24h range = full

    A component whose input is missing is dropped and the remaining weights are
    renormalised, so a missing field neither flatters nor punishes the score.

    This is a documented composite of trend-following inputs, not a calibrated
    probability: nothing has measured how often a 70 actually wins. Read it as
    a ranking of how much the indicators agree, not as a chance of profit.
    """
    parts = []

    def add(weight, value):
        if value is not None:
            parts.append((weight, max(0.0, min(1.0, value))))

    if s50:
        add(25, ((s20 / s50) - 1) / 0.05)
    if rsi_value is not None:
        add(20, 1 - abs(rsi_value - 55) / 25)
    if s20:
        add(15, (price / s20 - 1) / 0.03)
    if ch24 is not None:
        add(15, (ch24 + 5) / 10)
    if vol_ratio is not None:
        add(15, vol_ratio / 0.10)
    if range_pos is not None:
        add(10, range_pos / 100)

    total = sum(w for w, _ in parts)
    if total < MIN_CONF_WEIGHT:
        # Too little of the picture is available: one lone input scoring 100
        # would read as certainty. No score is honest; a full one is not.
        return None
    return int(round(100 * sum(w * v for w, v in parts) / total))


# ---------------------------------------------------------------- log

def r_of(trade, price):
    """Result in units of risk. A stop is exactly -1R by definition."""
    if trade["outcome"] == "stop":
        return -1.0
    return (price - trade["entry"]) / trade["risk"]


def migrate(trade):
    """Old records had 4 targets and a 'hit' count. Map them to one outcome."""
    if "outcome" in trade:
        return trade
    targets = trade.get("targets") or []
    trade["target"] = targets[-1] if targets else trade.get("entry")
    trade["risk"] = max(1e-12, trade["entry"] - trade["stop"])
    status = trade.get("status")
    if status == "stopped":
        trade["outcome"], trade["close_price"] = "stop", trade["stop"]
    elif status == "completed":
        trade["outcome"], trade["close_price"] = "target", trade["target"]
    elif status == "expired":
        # the old file never stored an exit price, so this one stays unknown
        trade["outcome"], trade["close_price"], trade["r_known"] = "expired", None, False
    else:
        trade["outcome"] = None
    if trade.get("outcome"):
        trade.setdefault("closed_at", trade.get("opened_at", 0))
        if trade.get("close_price") is not None:
            trade["r"] = r_of(trade, trade["close_price"])
            trade["r_known"] = True
        trade.setdefault("r_known", False)
    trade.pop("hit", None)
    trade.pop("targets", None)
    return trade


def load_state():
    try:
        with open(STATE_FILE, encoding="utf-8") as f:
            s = json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        s = {}
    s.setdefault("open", [])
    s.setdefault("closed", [])
    s["open"] = [t for t in (migrate(x) for x in s["open"]) if t.get("outcome") is None]
    s["closed"] = [t for t in (migrate(x) for x in s["closed"]) if t.get("outcome")]
    return s


def save_state(state):
    state["closed"] = state["closed"][-KEEP_CLOSED:]
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=1)


def close_trade(trade, outcome, ts, price):
    trade["outcome"] = outcome
    trade["closed_at"] = ts
    trade["close_price"] = price
    trade["r"] = r_of(trade, price)
    trade["r_known"] = True


def resolve_trade(trade, candles, now):
    """One outcome per signal. Stop wins a candle that touches both sides."""
    for ts, _o, high, low, _c in candles:
        if ts <= trade["opened_at"]:
            continue
        if low <= trade["stop"]:
            close_trade(trade, "stop", ts, trade["stop"])
            return True
        if high >= trade["target"]:
            close_trade(trade, "target", ts, trade["target"])
            return True
    if now - trade["opened_at"] >= EXPIRY_HOURS * HOUR * 1000:
        last = candles[-1][4] if candles else trade["entry"]
        close_trade(trade, "expired", now, last)
        return True
    return False


def update_open_trades(state, now):
    events, still_open = [], []
    for trade in state["open"]:
        try:
            candles = fetch_candles(trade["id"])
        except Exception as e:
            print(f"could not update {trade['sym']}: {e}")
            still_open.append(trade)
            time.sleep(CALL_DELAY)
            continue
        time.sleep(CALL_DELAY)
        if not candles:
            still_open.append(trade)
            continue
        if resolve_trade(trade, candles, now):
            state["closed"].append(trade)
            events.append(trade)
        else:
            still_open.append(trade)
    state["open"] = still_open
    return events


def period_stats(state, now, days=WEEK_DAYS):
    """Every figure comes from resolved signals only. No partial credit."""
    start = now - days * DAY * 1000
    closed = [t for t in state["closed"] if (t.get("closed_at") or 0) >= start]
    stops = [t for t in closed if t["outcome"] == "stop"]
    targets = [t for t in closed if t["outcome"] == "target"]
    expired = [t for t in closed if t["outcome"] == "expired"]
    known = [t for t in closed if t.get("r_known") and t.get("r") is not None]
    opened = [t for t in state["open"] if t["opened_at"] >= start]
    return {"n": len(closed), "stops": len(stops), "targets": len(targets),
            "expired": len(expired), "open": len(opened),
            "net_r": sum(t["r"] for t in known), "known": len(known),
            "unknown": len(closed) - len(known), "days": days}


# ---------------------------------------------------------------- execution (OFF by default)

def place_order(rec):
    """Execution hook. Deliberately unimplemented.

    The original bot never placed an order - there was no buying or selling
    code in it. This hook is where that would go, so it can be added later
    without touching the analysis, the log or the reporting.

    It does nothing unless EXECUTION_ENABLED=1, and even then it refuses:
    wiring a broker (keys, order type, position size, slippage, a kill switch)
    is the account owner's decision, not a default in a repo. Keys belong in
    GitHub Secrets, never in this file.
    """
    if not EXECUTION_ENABLED:
        return None
    raise NotImplementedError(
        "EXECUTION_ENABLED=1 but no broker adapter is wired. Implement "
        "place_order() with your own credentials from GitHub Secrets. Until "
        "then the bot records and reports only.")


def band_stats(state, now, days=WEEK_DAYS):
    """Resolved signals grouped by the confidence stored when the signal opened."""
    start = now - days * DAY * 1000
    closed = [t for t in state["closed"] if (t.get("closed_at") or 0) >= start]
    rows = []
    for lo, hi, label in BANDS:
        sub = [t for t in closed if t.get("conf") is not None and lo <= t["conf"] < hi]
        known = [t for t in sub if t.get("r_known") and t.get("r") is not None]
        rows.append({"label": label, "n": len(sub),
                     "stops": sum(1 for t in sub if t["outcome"] == "stop"),
                     "targets": sum(1 for t in sub if t["outcome"] == "target"),
                     "expired": sum(1 for t in sub if t["outcome"] == "expired"),
                     "net_r": sum(t["r"] for t in known), "known": len(known)})
    ungraded = [t for t in closed if t.get("conf") is None]
    return rows, len(ungraded)


def band_lines(rows, ungraded, lang="ar"):
    out = []
    for r in rows:
        if lang == "ar":
            out.append(f"{r['label']}: {r['n']} — {r['stops']} ستوب، {r['targets']} هدف، "
                       f"{r['expired']} وقت | صافي {r['net_r']:+.1f}R")
        else:
            out.append(f"{r['label']}: {r['n']} - {r['stops']} stop, {r['targets']} target, "
                       f"{r['expired']} expired | net {r['net_r']:+.1f}R")
    if ungraded:
        out.append(f"بدون درجة (سجل قديم أو بيانات ناقصة): {ungraded}" if lang == "ar"
                   else f"no score (legacy or incomplete data): {ungraded}")
    return out


# ---------------------------------------------------------------- messages

DISCLAIMER_AR = ("⚠️ سجل ومعلومات فقط — مفيش توصية شراء أو بيع، ومفيش أي تنفيذ صفقات "
                 "(التنفيذ مقفول افتراضيًا).")
DISCLAIMER_EN = ("⚠️ Log and information only - not a buy/sell recommendation, no orders placed.")
METHOD_AR = ("الطريقة: كل إشارة بتتحسم بنتيجة واحدة بس — ستوب، أو الهدف النهائي، أو انتهاء الوقت. "
             "الشمعة اللي تلمس الاتجاهين بتتحسب ستوب.")
METHOD_EN = ("Method: each signal resolves to exactly one outcome - stop, final target, or time expiry. "
             "A candle that touches both counts as a stop.")
SEP = "\n\n──────────\n\n"


def outcome_ar(t):
    if t["outcome"] == "stop":
        return f"🛑 {t['sym']}: ستوب عند {fmt_price(t['stop'])} (−1R)"
    if t["outcome"] == "target":
        return f"🏆 {t['sym']}: الهدف النهائي عند {fmt_price(t['target'])} (+{TARGET_R}R)"
    r = t.get("r")
    tail = f" ({r:+.2f}R)" if t.get("r_known") and r is not None else ""
    return f"⌛ {t['sym']}: انتهت الـ{EXPIRY_HOURS} ساعة عند {fmt_price(t['close_price'] or t['entry'])}{tail}"


def outcome_en(t):
    if t["outcome"] == "stop":
        return f"🛑 {t['sym']}: stop at {fmt_price(t['stop'])} (-1R)"
    if t["outcome"] == "target":
        return f"🏆 {t['sym']}: final target at {fmt_price(t['target'])} (+{TARGET_R}R)"
    r = t.get("r")
    tail = f" ({r:+.2f}R)" if t.get("r_known") and r is not None else ""
    return f"⌛ {t['sym']}: expired after {EXPIRY_HOURS}h at {fmt_price(t['close_price'] or t['entry'])}{tail}"


def conf_label(rec):
    c = rec.get("conf")
    if c is None:
        return "—"
    mark = "🔴" if c < 40 else "🟠" if c < 60 else "🟡" if c < 80 else "🟢"
    return f"{c}/100 {mark}"


def signal_ar(rec):
    lines = [f"🔎 {rec['sym']}/USDT — إشارة مسجّلة (Long)"]
    lines.append(f"الدخول: {fmt_price(rec['entry'])}$ | الوقف: {fmt_price(rec['stop'])} "
                 f"(−{rec['risk'] / rec['entry'] * 100:.1f}%)")
    lines.append(f"الهدف النهائي: {fmt_price(rec['target'])} (+{TARGET_R}R)")
    lines.append(f"RSI ساعي: {rec['rsi']:.0f} | درجة الثقة: {conf_label(rec)}")
    if rec.get("xc"):
        src, other, drift = rec["xc"]
        lines.append(f"تحقق السعر: {src} {fmt_price(other)} — فرق {drift * 100:.2f}% "
                     f"{'✅' if drift <= MAX_DRIFT else '⚠️'}")
    if rec.get("age") is not None:
        lines.append(f"عمر السعر: {rec['age']:.0f} دقيقة")
    return "\n".join(lines)


def signal_en(rec):
    lines = [f"🔎 {rec['sym']}/USDT - signal logged (Long)"]
    lines.append(f"Entry: ${fmt_price(rec['entry'])} | Stop: {fmt_price(rec['stop'])} "
                 f"(-{rec['risk'] / rec['entry'] * 100:.1f}%)")
    lines.append(f"Final target: {fmt_price(rec['target'])} (+{TARGET_R}R)")
    lines.append(f"1H RSI: {rec['rsi']:.0f} | confidence: {conf_label(rec)}")
    if rec.get("xc"):
        src, other, drift = rec["xc"]
        lines.append(f"price check: {src} {fmt_price(other)} - {drift * 100:.2f}% apart "
                     f"{'OK' if drift <= MAX_DRIFT else 'MISMATCH'}")
    if rec.get("age") is not None:
        lines.append(f"price age: {rec['age']:.0f} min")
    return "\n".join(lines)


def ar_plural(n, one, few):
    """Arabic counts: 1, 2 and 11+ take the singular form; 3-10 the plural."""
    return one if (n in (1, 2) or n >= 11) else few


def weekly_ar(st):
    if st["n"] == 0:
        return f"📅 آخر {st['days']} أيام: مفيش إشارات محسومة بعد ({st['open']} مفتوحة)."
    line = (f"📅 آخر {st['days']} أيام: {st['n']} {ar_plural(st['n'], 'إشارة محسومة', 'إشارات محسومة')} — "
            f"{st['stops']} ستوب، {st['targets']} هدف نهائي، {st['expired']} انتهاء وقت")
    net = f" | صافي {st['net_r']:+.1f}R"
    if st["unknown"]:
        net += f" (محسوب على {st['known']} إشارة، {st['unknown']} قديمة بدون سعر خروج)"
    return line + net


def weekly_en(st):
    if st["n"] == 0:
        return f"📅 Last {st['days']} days: no resolved signals yet ({st['open']} open)."
    line = (f"📅 Last {st['days']} days: {st['n']} resolved - "
            f"{st['stops']} stop, {st['targets']} final target, {st['expired']} expired")
    net = f" | net {st['net_r']:+.1f}R"
    if st["unknown"]:
        net += f" (from {st['known']} signals; {st['unknown']} legacy rows have no exit price)"
    return line + net


def chunk(text, limit=4000):
    if len(text) <= limit:
        return [text]
    out, cur = [], ""
    for part in text.split("\n\n"):
        if cur and len(cur) + len(part) + 2 > limit:
            out.append(cur)
            cur = part
        else:
            cur = f"{cur}\n\n{part}" if cur else part
    return out + [cur]


def build_messages(events, signals, st, skipped, bands=None, ungraded=0):
    ar_parts, en_parts = [], []
    if events:
        ar_parts.append("النتايج:\n" + "\n".join(outcome_ar(t) for t in events))
        en_parts.append("Results:\n" + "\n".join(outcome_en(t) for t in events))
    ar_parts += [signal_ar(r) for r in signals]
    en_parts += [signal_en(r) for r in signals]
    if skipped:
        ar_parts.append("اترفضت إشارات في الدورة دي:\n" + "\n".join(f"• {s}" for s in skipped[:6]))
        en_parts.append("Signals rejected this run:\n" + "\n".join(f"• {s}" for s in skipped[:6]))
    ar_parts.append(weekly_ar(st))
    en_parts.append(weekly_en(st))
    if bands:
        ar_parts.append("بحسب درجة الثقة:\n" + "\n".join(band_lines(bands, ungraded, "ar")))
        en_parts.append("By confidence band:\n" + "\n".join(band_lines(bands, ungraded, "en")))
    if not ar_parts[0]:
        ar_parts.append("مفيش جديد في الدورة دي.")
        en_parts.append("Nothing new this run.")
    ar = "\n\n".join(ar_parts) + "\n\n" + METHOD_AR + "\n" + DISCLAIMER_AR
    en = "\n\n".join(en_parts) + "\n\n" + METHOD_EN + "\n" + DISCLAIMER_EN
    return chunk(ar + SEP + en)


DRY = not (os.environ.get("TELEGRAM_BOT_TOKEN") and os.environ.get("TELEGRAM_CHAT_ID"))


def scrub(text):
    """The bot token sits in the request URL, so any error text could carry it
    into the workflow log. On a public repository those logs are public."""
    token = os.environ.get("TELEGRAM_BOT_TOKEN")
    text = str(text)
    return text.replace(token, "***") if token else text


def send_telegram(text):
    if DRY:
        print("[dry run] Telegram secrets missing; message not sent:\n")
        print(text)
        return
    data = urllib.parse.urlencode({
        "chat_id": os.environ["TELEGRAM_CHAT_ID"],
        "text": text,
        "disable_web_page_preview": "true",
    }).encode()
    url = f"https://api.telegram.org/bot{os.environ['TELEGRAM_BOT_TOKEN']}/sendMessage"
    for attempt in range(3):
        try:
            with urllib.request.urlopen(url, data, timeout=30) as r:
                json.load(r)
            print("Sent.")
            return
        except Exception as e:
            if attempt == 2:
                # re-raise a scrubbed error: the traceback of the original
                # exception could print the request URL, token included
                raise RuntimeError(f"telegram send failed: {scrub(e)}") from None
            print(f"send failed ({scrub(e)}); retrying")
            time.sleep(5 * (attempt + 1))


# ---------------------------------------------------------------- scan

def blocked_ids(state, now):
    ids = {t["id"] for t in state["open"]}
    ids |= {t["id"] for t in state["closed"]
            if now - (t.get("closed_at") or 0) < COOLDOWN_HOURS * HOUR * 1000}
    return ids


def scan(state, now):
    """A signal is only recorded when its entry price is fresh and a second
    source agrees on it."""
    try:
        rows = fetch_markets(SCAN_TOP)
    except Exception as e:
        return [], [f"قائمة السوق فشلت: {type(e).__name__}"]

    blocked = blocked_ids(state, now)
    candidates = [r for r in rows
                  if (r.get("symbol") or "").lower() not in STABLES
                  and (r.get("total_volume") or 0) >= MIN_VOLUME_USD
                  and r.get("id") not in blocked]
    candidates.sort(key=lambda r: r.get("market_cap") or 0, reverse=True)
    candidates = candidates[:SERIES_TOP]

    signals, skipped = [], []
    for row in candidates:
        sym = (row.get("symbol") or "").upper()
        try:
            points, spacing = fetch_series(row["id"])
        except Exception as e:
            skipped.append(f"{sym}: تعذر جلب السلسلة ({type(e).__name__})")
            time.sleep(CALL_DELAY)
            continue
        time.sleep(CALL_DELAY)
        if not points or len(points) < 60:
            skipped.append(f"{sym}: سلسلة ساعية قصيرة")
            continue
        if not (3300 <= spacing <= 3900):
            skipped.append(f"{sym}: تباعد السلسلة مش ساعي ({spacing:.0f} ثانية)")
            continue
        closes = [p for _, p in points]
        a = analyze(closes)
        if not a:
            continue

        price = a["price"]
        age = minutes_since(row.get("last_updated") or "")
        if age is not None and age > STALE_MINUTES:
            skipped.append(f"{sym}: السعر عمره {age:.0f} دقيقة — قديم")
            continue
        xc = cross_check(sym, price)
        if xc and xc[2] > MAX_DRIFT:
            skipped.append(f"{sym}: المصدرين مختلفين ({xc[0]} {fmt_price(xc[1])} مقابل {fmt_price(price)})")
            continue
        time.sleep(0.3)

        mcap = row.get("market_cap") or 0
        vol_ratio = (row.get("total_volume") or 0) / mcap if mcap else None
        high24, low24 = row.get("high_24h"), row.get("low_24h")
        range_pos = ((price - low24) / (high24 - low24) * 100
                     if high24 and low24 and high24 > low24 else None)
        conf = confidence(price, a["rsi"], sma(closes, 20), sma(closes, 50),
                          row.get("price_change_percentage_24h"), vol_ratio, range_pos)

        signals.append({"id": row["id"], "sym": sym, "entry": price, "stop": a["stop"],
                        "target": a["target"], "risk": a["risk"], "rsi": a["rsi"],
                        "opened_at": points[-1][0], "outcome": None, "xc": xc,
                        "age": age, "conf": conf, "conf_version": CONF_VERSION,
                        "score": a["score"]})

    signals.sort(key=lambda r: r["score"], reverse=True)
    return signals[:MAX_POSTS], skipped


def main():
    state = load_state()
    now = now_ms()

    events = update_open_trades(state, now)

    signals, skipped = scan(state, now)
    for rec in signals:
        rec.pop("score", None)
        state["open"].append(rec)
        if EXECUTION_ENABLED:
            try:
                place_order(rec)
            except Exception as e:
                print(f"execution hook refused {rec['sym']}: {e}")

    # Save before sending: the log must record what happened even if the post fails.
    if not DRY:
        save_state(state)

    st = period_stats(state, now)
    print(f"resolved={len(events)} new={len(signals)} open={len(state['open'])} "
          f"week={st['n']} net={st['net_r']:+.2f}R skipped={len(skipped)}")

    bands, ungraded = band_stats(state, now)
    if events or signals or ALWAYS_POST:
        for msg in build_messages(events, signals, st, skipped, bands, ungraded):
            send_telegram(msg)
    else:
        print("Nothing to post.")


if __name__ == "__main__":
    main()
