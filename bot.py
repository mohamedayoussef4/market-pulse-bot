"""Crypto scanner -> Telegram channel (Arabic + English) with a public track record.

Each run:
  1. Updates open trades (target hit / stop hit / expired) and announces the result.
  2. Scans the top coins and opens new setups (never a coin that already has an open trade).
  3. Posts everything, then saves state to trades.json (committed back by the workflow).

Standard library only. Information only, not financial advice."""
import json
import os
import time
import urllib.error
import urllib.parse
import urllib.request

SCAN_TOP = int(os.environ.get("SCAN_TOP", "40"))    # how many top coins to scan
MAX_POSTS = int(os.environ.get("MAX_POSTS", "3"))   # max NEW setups per run
ALWAYS_POST = os.environ.get("ALWAYS_POST", "0") == "1"
STATE_FILE = os.environ.get("STATE_FILE", "trades.json")
CALL_DELAY = 3  # seconds between CoinGecko calls (free API rate limit)

TARGET_R = (1, 2, 3, 4)          # take-profit levels as multiples of the risk
MIN_RISK, MAX_RISK = 0.02, 0.08  # stop-loss distance limits (2%..8% of entry)
EXPIRY_HOURS = 72                # unresolved trades are closed after this long
COOLDOWN_HOURS = 12              # don't reopen a coin right after it closed
MIN_CLOSED_FOR_STATS = 5         # show the track record once there is enough history
KEEP_CLOSED = 200
HOUR_MS = 3600 * 1000
STABLES = {"usdt", "usdc", "dai", "tusd", "fdusd", "usde", "usds", "busd", "usdd",
           "pyusd", "usdp", "gusd", "frax", "lusd", "usdy", "usd1", "susd", "eurc"}


# ---------------------------------------------------------------- data

def now_ms():
    return int(time.time() * 1000)


def get_json(url, retries=2):
    req = urllib.request.Request(url, headers={"User-Agent": "crypto-channel-bot/1.0"})
    for attempt in range(retries + 1):
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                return json.load(r)
        except urllib.error.HTTPError as e:
            if e.code == 429 and attempt < retries:
                time.sleep(25)  # rate limited: wait and retry
                continue
            raise


def fetch_top_coins(n):
    url = ("https://api.coingecko.com/api/v3/coins/markets?vs_currency=usd"
           f"&order=market_cap_desc&per_page={n}&page=1")
    return [(c["id"], c["symbol"].upper()) for c in get_json(url)
            if c["symbol"].lower() not in STABLES]


def fetch_series(coin_id):
    """Hourly (timestamp_ms, price) points for the last 3 days (CoinGecko free API)."""
    url = f"https://api.coingecko.com/api/v3/coins/{coin_id}/market_chart?vs_currency=usd&days=3"
    return [(int(t), p) for t, p in get_json(url)["prices"]]


# ---------------------------------------------------------------- analysis

def sma(prices, n):
    return sum(prices[-n:]) / n


def rsi(prices, period=14):
    """Wilder's RSI."""
    gains, losses = [], []
    for a, b in zip(prices[:-1], prices[1:]):
        d = b - a
        gains.append(max(d, 0))
        losses.append(max(-d, 0))
    avg_gain = sum(gains[:period]) / period
    avg_loss = sum(losses[:period]) / period
    for g, l in zip(gains[period:], losses[period:]):
        avg_gain = (avg_gain * (period - 1) + g) / period
        avg_loss = (avg_loss * (period - 1) + l) / period
    if avg_loss == 0:
        return 100.0
    return 100 - 100 / (1 + avg_gain / avg_loss)


def fmt(p):
    if p >= 100:
        return f"{p:,.0f}"
    if p >= 1:
        return f"{p:,.2f}"
    if p >= 0.1:
        return f"{p:.4f}"
    return f"{p:.6f}"


def analyze(prices):
    """Return analysis dict, or None if data is unusable (too short / flat)."""
    if len(prices) < 60:
        return None
    price = prices[-1]
    if (max(prices) - min(prices)) / price < 0.005:  # flat -> stablecoin-like
        return None
    r = rsi(prices)
    s20, s50 = sma(prices, 20), sma(prices, 50)
    up = s20 > s50
    change = (price / prices[-25] - 1) * 100
    low24, high24 = min(prices[-24:]), max(prices[-24:])

    a = {"price": price, "rsi": r, "change": change, "up": up,
         "support": low24, "resistance": high24, "setup": False}

    if up and r < 70:
        # Long setup: stop just under the 24h low, clamped to 2%..8% risk
        risk = price - low24 * 0.995
        risk = min(max(risk, price * MIN_RISK), price * MAX_RISK)
        a["setup"] = True
        a["entry"] = price
        a["stop"] = price - risk
        a["stop_pct"] = -risk / price * 100
        a["targets"] = [(price + risk * k, risk * k / price * 100) for k in TARGET_R]
        # ranking score: stronger trend is better; RSI near 55 is the sweet spot
        a["score"] = (s20 / s50 - 1) * 100 - abs(r - 55) / 10
    return a


# ---------------------------------------------------------------- state

def load_state():
    try:
        with open(STATE_FILE, encoding="utf-8") as f:
            s = json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        s = {}
    s.setdefault("open", [])
    s.setdefault("closed", [])
    return s


def save_state(state):
    state["closed"] = state["closed"][-KEEP_CLOSED:]
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=1)


def trade_from_setup(coin_id, sym, a, ts):
    return {"id": coin_id, "sym": sym, "entry": a["entry"], "stop": a["stop"],
            "targets": [t for t, _ in a["targets"]], "opened_at": ts, "hit": 0}


def resolve_trade(trade, series, now):
    """Walk hourly points after the entry. Returns (events, closed?).
    events: list of tuples (kind, k_or_None, price). Mutates trade['hit'].
    Limitation: hourly points can miss intra-hour wicks."""
    events = []
    for ts, p in series:
        if ts <= trade["opened_at"]:
            continue
        if p <= trade["stop"]:
            trade["status"], trade["closed_at"] = "stopped", ts
            events.append(("stop", trade["hit"], trade["stop"]))
            return events, True
        for k, tp in enumerate(trade["targets"], 1):
            if k > trade["hit"] and p >= tp:
                trade["hit"] = k
                events.append(("tp", k, tp))
        if trade["hit"] == len(trade["targets"]):
            trade["status"], trade["closed_at"] = "completed", ts
            events.append(("done", trade["hit"], p))
            return events, True
    if now - trade["opened_at"] >= EXPIRY_HOURS * HOUR_MS:
        trade["status"], trade["closed_at"] = "expired", now
        events.append(("expired", trade["hit"], series[-1][1] if series else trade["entry"]))
        return events, True
    return events, False


def update_open_trades(state, now):
    """Refresh every open trade; returns list of (sym, event) to announce."""
    announce, still_open = [], []
    for trade in state["open"]:
        try:
            series = fetch_series(trade["id"])
        except Exception as e:
            print(f"could not update {trade['sym']}: {e}")
            still_open.append(trade)
            time.sleep(CALL_DELAY)
            continue
        time.sleep(CALL_DELAY)
        events, closed = resolve_trade(trade, series, now)
        announce += [(trade["sym"], ev) for ev in events]
        (state["closed"] if closed else still_open).append(trade)
    state["open"] = still_open
    return announce


def stats(state):
    closed = state["closed"]
    n = len(closed)
    if n < MIN_CLOSED_FOR_STATS:
        return None
    reached = sum(1 for t in closed if t["hit"] >= 1)
    stopped = sum(1 for t in closed if t["status"] == "stopped" and t["hit"] == 0)
    return {"n": n, "reached_pct": reached / n * 100, "stopped_pct": stopped / n * 100}


# ---------------------------------------------------------------- messages

DISCLAIMER_AR = ("⚠️ للمعلومات فقط وليست توصية مالية. التداول ينطوي على مخاطر، "
                 "والمسؤولية على المتداول وحده.")
DISCLAIMER_EN = ("⚠️ Information only, not financial advice. Trading involves risk; "
                 "you are solely responsible for your decisions.")
SEP = "\n\n──────────\n\n"


def block_ar(sym, a):
    head = f"📊 {sym}/USDT | الإطار الساعي\nالسعر الحالي: {fmt(a['price'])}$ ({a['change']:+.1f}% / 24س)"
    lines = [head, "", "✅ فرصة شراء (Long)", f"🔹 الدخول: {fmt(a['entry'])}"]
    for i, (p, pct) in enumerate(a["targets"], 1):
        lines.append(f"🎯 الهدف {i}: {fmt(p)} (+{pct:.1f}%)")
    lines.append(f"🛑 وقف الخسارة: {fmt(a['stop'])} ({a['stop_pct']:.1f}%)")
    lines.append(f"RSI: {a['rsi']:.0f}")
    return "\n".join(lines)


def block_en(sym, a):
    head = f"📊 {sym}/USDT | 1H\nPrice: ${fmt(a['price'])} ({a['change']:+.1f}% / 24h)"
    lines = [head, "", "✅ Long setup", f"🔹 Entry: {fmt(a['entry'])}"]
    for i, (p, pct) in enumerate(a["targets"], 1):
        lines.append(f"🎯 TP{i}: {fmt(p)} (+{pct:.1f}%)")
    lines.append(f"🛑 Stop loss: {fmt(a['stop'])} ({a['stop_pct']:.1f}%)")
    lines.append(f"RSI: {a['rsi']:.0f}")
    return "\n".join(lines)


def event_ar(sym, ev):
    kind, k, price = ev
    if kind == "tp":
        return f"🎯 {sym}: تحقق الهدف {k} عند {fmt(price)} ✅"
    if kind == "done":
        return f"🏆 {sym}: تحققت الأهداف الأربعة"
    if kind == "stop":
        if k:
            return f"🛑 {sym}: ارتد السعر وضرب الوقف ({fmt(price)}) بعد تحقيق الهدف {k}"
        return f"🛑 {sym}: ضرب وقف الخسارة ({fmt(price)}) قبل أي هدف"
    return f"⌛ {sym}: أُغلقت الصفقة بعد {EXPIRY_HOURS} ساعة (أعلى هدف محقق: {k or 'لا يوجد'})"


def event_en(sym, ev):
    kind, k, price = ev
    if kind == "tp":
        return f"🎯 {sym}: TP{k} reached at {fmt(price)} ✅"
    if kind == "done":
        return f"🏆 {sym}: all 4 targets reached"
    if kind == "stop":
        if k:
            return f"🛑 {sym}: reversed and hit the stop ({fmt(price)}) after TP{k}"
        return f"🛑 {sym}: stop loss hit ({fmt(price)}) before any target"
    return f"⌛ {sym}: closed after {EXPIRY_HOURS}h (highest target: {k or 'none'})"


def stats_lines(st):
    ar = (f"📈 سجل النتائج (آخر {st['n']} صفقة مغلقة): وصلت للهدف 1 أو أكثر "
          f"{st['reached_pct']:.0f}% | ضربت الوقف مباشرة {st['stopped_pct']:.0f}%")
    en = (f"📈 Track record (last {st['n']} closed trades): reached TP1+ "
          f"{st['reached_pct']:.0f}% | stopped out directly {st['stopped_pct']:.0f}%")
    return ar, en


def chunk(text, limit=4000):
    """Split on blank lines so each Telegram message stays under the limit."""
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


def build_messages(announce, setups, st, scanned):
    ar_parts, en_parts = [], []
    if announce:
        ar_parts.append("\n".join(event_ar(s, e) for s, e in announce))
        en_parts.append("\n".join(event_en(s, e) for s, e in announce))
    if setups:
        ar_parts += [block_ar(s, a) for s, a in setups]
        en_parts += [block_en(s, a) for s, a in setups]
    if not ar_parts:  # ALWAYS_POST with nothing to report
        ar_parts.append(f"⏸ لا توجد فرص واضحة الآن (تم فحص {scanned} عملة).")
        en_parts.append(f"⏸ No clear setups right now ({scanned} coins scanned).")
    if st:
        sa, se = stats_lines(st)
        ar_parts.append(sa)
        en_parts.append(se)
    ar = "\n\n".join(ar_parts) + "\n\n" + DISCLAIMER_AR
    en = "\n\n".join(en_parts) + "\n\n" + DISCLAIMER_EN
    return chunk(ar + SEP + en)


DRY = not (os.environ.get("TELEGRAM_BOT_TOKEN") and os.environ.get("TELEGRAM_CHAT_ID"))


def send_telegram(text):
    if DRY:
        print("[dry run] Telegram secrets missing; message not sent:\n")
        print(text)
        return
    data = urllib.parse.urlencode({"chat_id": os.environ["TELEGRAM_CHAT_ID"], "text": text}).encode()
    url = f"https://api.telegram.org/bot{os.environ['TELEGRAM_BOT_TOKEN']}/sendMessage"
    urllib.request.urlopen(url, data, timeout=30)
    print("Sent.")


# ---------------------------------------------------------------- scan & run

def scan(coins, skip_ids):
    """Analyze coins (except skip_ids); return (ranked [(sym, a)], scanned count)."""
    setups, scanned = [], 0
    for coin_id, sym in coins:
        if coin_id in skip_ids:
            continue
        try:
            series = fetch_series(coin_id)
            a = analyze([p for _, p in series])
        except Exception as e:  # one bad coin must not kill the run
            print(f"skip {sym}: {e}")
            time.sleep(CALL_DELAY)
            continue
        time.sleep(CALL_DELAY)
        if a is None:
            continue
        scanned += 1
        if a["setup"]:
            a["id"], a["ts"] = coin_id, series[-1][0]
            setups.append((sym, a))
    setups.sort(key=lambda x: x[1]["score"], reverse=True)
    return setups, scanned


def blocked_ids(state, now):
    ids = {t["id"] for t in state["open"]}
    ids |= {t["id"] for t in state["closed"]
            if now - t.get("closed_at", 0) < COOLDOWN_HOURS * HOUR_MS}
    return ids


def main():
    state = load_state()
    now = now_ms()

    announce = update_open_trades(state, now)

    coins = fetch_top_coins(SCAN_TOP)
    time.sleep(CALL_DELAY)
    setups, scanned = scan(coins, blocked_ids(state, now))
    new = setups[:MAX_POSTS]
    for sym, a in new:
        state["open"].append(trade_from_setup(a["id"], sym, a, a["ts"]))

    print(f"scanned={scanned} new={len(new)} updates={len(announce)} open={len(state['open'])}")
    if announce or new or ALWAYS_POST:
        for msg in build_messages(announce, new, stats(state), scanned):
            send_telegram(msg)
    else:
        print("Nothing to post.")

    if not DRY:  # only persist after a successful send; dry runs must not mark trades as posted
        save_state(state)


if __name__ == "__main__":
    main()
