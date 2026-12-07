"""V5.4.18-derived deterministic analysis functions. Scores are not probabilities."""
import math
ATR_MIN_PCT = 0.05
ATR_MAX_PCT = 1.50
ATR_WARN_PCT = 0.80
EXTENSION_GATE_PCT = 2.0
EXTENSION_WARN_PCT = 1.0
MIN_5M_TURNOVER = 200000.0

def _num(value, default=None):
    if isinstance(value, bool):
        return default
    try:
        n = float(value)
        if n != n or n in (float("inf"), float("-inf")):
            return default
        return n
    except (TypeError, ValueError):
        return default

def evaluate_signal(features):
    """Conservative quality ranking. Scores are not win probabilities."""
    f = features or {}
    direction = str(f.get("direction", "LONG")).upper()
    if direction not in ("LONG", "SHORT"):
        direction = "LONG"
    price = _num(f.get("price"))
    if price is None or price <= 0:
        return _result(0, "F", "NO TRADE", direction, ["Missing/invalid price"], {}, False)

    reasons, components, gates = [], {}, []
    total = 0.0
    critical = ("ema9", "ema20", "rsi", "rvol", "vwap", "rr_t1", "atr_pct", "candle_close_location")
    valid_count = sum(_num(f.get(k)) is not None for k in critical)
    data_quality = round(valid_count / len(critical) * 100)

    # Trend alignment (20). Missing EMA/MTF values are never silently treated as neutral.
    ema9, ema20, ema50 = (_num(f.get(k)) for k in ("ema9", "ema20", "ema50"))
    trend_score = 0
    if ema9 is not None and ema20 is not None and ema9 > 0 and ema20 > 0:
        partial = (ema9 > ema20) if direction == "LONG" else (ema9 < ema20)
        if ema50 is not None and ema50 > 0:
            aligned = (ema9 > ema20 > ema50) if direction == "LONG" else (ema9 < ema20 < ema50)
            trend_score = 12 if aligned else (4 if partial else 0)
        else:
            trend_score = 8 if partial else 0
            reasons.append("EMA50 unavailable in early session; trend score uses EMA9/EMA20 only")
    else:
        reasons.append("EMA9/EMA20 trend data incomplete — score capped")
        gates.append("Critical EMA data missing")
    mtf_score = 0
    for key, weight in zip(("trend_1h", "trend_15m", "trend_5m"), (3, 3, 2)):
        val = str(f.get(key, "")).upper()
        wanted = ("BULL", "BULLISH", "LONG") if direction == "LONG" else ("BEAR", "BEARISH", "SHORT")
        opposite = ("BEAR", "BEARISH", "SHORT") if direction == "LONG" else ("BULL", "BULLISH", "LONG")
        if val in wanted:
            mtf_score += weight
        elif val in opposite:
            reasons.append(key.upper() + " conflicts with direction")
    trend_score += mtf_score
    components["trend"] = round(min(20, trend_score), 1)
    total += components["trend"]

    # Momentum (15), range-checked.
    rsi = _num(f.get("rsi")); momentum = 0
    if rsi is None or not 0 <= rsi <= 100:
        reasons.append("RSI missing/invalid"); gates.append("Critical RSI data missing/invalid")
    elif direction == "LONG":
        momentum = 10 if 52 <= rsi <= 68 else (6 if 48 <= rsi < 52 or 68 < rsi <= 74 else (2 if 40 <= rsi < 48 else 0))
    else:
        momentum = 10 if 32 <= rsi <= 48 else (6 if 48 < rsi <= 52 or 26 <= rsi < 32 else (2 if 52 < rsi <= 60 else 0))
    macd = f.get("macd_confirmed")
    if macd is True: momentum += 5
    elif macd is False: reasons.append("MACD does not confirm direction")
    components["momentum"] = round(min(15, momentum), 1); total += components["momentum"]

    # Volume (15); RVOL is compared against previous completed candles by feature builder.
    rvol = _num(f.get("rvol")); volume_score = 0
    if rvol is None or rvol < 0:
        reasons.append("Relative volume missing/invalid"); gates.append("Relative volume unavailable")
    else:
        volume_score = 15 if rvol >= 1.8 else (12 if rvol >= 1.4 else (8 if rvol >= 1.1 else (3 if rvol >= 0.8 else 0)))
    components["volume"] = volume_score; total += volume_score

    # Price action: confirmed breakout only; retest is independently detected.
    breakout = f.get("breakout_confirmed") is True
    retest = f.get("retest_confirmed") is True
    pa = (10 if breakout else 0) + (5 if retest else 0)
    components["price_action"] = pa; total += pa
    if retest and not breakout: reasons.append("Retest flag without breakout — ignored")

    # VWAP direction.
    vwap = _num(f.get("vwap")); vwap_score = 0
    if vwap is None or vwap <= 0:
        reasons.append("VWAP missing/invalid"); gates.append("VWAP unavailable")
    elif (price >= vwap if direction == "LONG" else price <= vwap): vwap_score = 10
    components["vwap"] = vwap_score; total += vwap_score

    # Market/sector context (10). V3.1: when not supplied, the unscored points are
    # removed from the denominator (score is normalized) instead of silently
    # capping every signal at 90 and making A+ unreachable.
    breadth = _num(f.get("market_breadth")); sector = _num(f.get("sector_strength")); context = 0
    breadth_ok = breadth is not None and 0 <= breadth <= 100
    sector_ok = sector is not None and -100 <= sector <= 100
    if breadth_ok:
        context += 5 if (breadth >= 55 if direction == "LONG" else breadth <= 45) else (2 if 45 < breadth < 55 else 0)
    else: reasons.append("Market breadth unavailable (not scored; score normalized)")
    if sector_ok:
        context += 5 if (sector >= 0 if direction == "LONG" else sector <= 0) else 0
    else: reasons.append("Sector strength unavailable (not scored; score normalized)")
    components["market_sector"] = context; total += context
    max_total = 90 + (5 if breadth_ok else 0) + (5 if sector_ok else 0)

    # Risk reward, validated directionally.
    rr = _num(f.get("rr_t1")); rr_score = 0
    if rr is None or rr <= 0:
        reasons.append("T1 risk/reward missing/invalid")
    else:
        rr_score = 10 if rr >= 2.0 else (7 if rr >= 1.5 else (3 if rr >= 1.2 else 0))
        if rr < 1.2: reasons.append("T1 risk/reward below 1.2 — rejected")
    components["risk_reward"] = rr_score; total += rr_score
    if rr is None or rr < 1.2: gates.append("Minimum R:R gate failed")

    # Candle close location, validated as 0..1.
    clv = _num(f.get("candle_close_location")); candle = 0
    if clv is None or not 0 <= clv <= 1:
        reasons.append("Candle close-location missing/invalid")
    else:
        candle = 5 if (clv >= 0.75 if direction == "LONG" else clv <= 0.25) else (2 if (clv >= 0.55 if direction == "LONG" else clv <= 0.45) else 0)
    components["candle"] = candle; total += candle

    # Hard risk gates and validation.
    for flag, message in (("data_fresh", "Market data stale"), ("liquidity_ok", "Liquidity filter failed")):
        if f.get(flag) is False: gates.append(message)
        elif f.get(flag) is None: reasons.append(flag.replace("_", " ").title() + " not supplied")
    spread = _num(f.get("spread_pct"))
    if spread is not None and (spread < 0 or spread > 0.5): gates.append("Spread too wide/invalid (>0.5%)")
    elif spread is None: reasons.append("Spread unavailable: execution-cost risk is not scored")
    extension = _num(f.get("extension_pct"))
    if extension is not None and (extension < 0 or extension > EXTENSION_GATE_PCT):
        gates.append(f"Price overextended from EMA20 (>{EXTENSION_GATE_PCT:g}%)")
    atr_pct = _num(f.get("atr_pct"))
    if atr_pct is None or atr_pct <= 0: reasons.append("ATR unavailable"); gates.append("ATR data unavailable")
    elif not ATR_MIN_PCT <= atr_pct <= ATR_MAX_PCT:
        gates.append(f"5m ATR outside {ATR_MIN_PCT:g}–{ATR_MAX_PCT:g}% range")
    if f.get("data_fresh") is not True: gates.append("Freshness not confirmed")
    if f.get("liquidity_ok") is not True: gates.append("Liquidity not confirmed")

    total = total / max_total * 100.0
    total = int(round(max(0, min(100, total))))
    # Evidence guard: too little core evidence is UNGRADED, never F.
    if data_quality < 50:
        reasons.append(f"Insufficient core technical evidence ({data_quality}%): quality grade withheld")
        return _result(total, "UNGRADED", "DATA UNAVAILABLE", direction, reasons, components, False, data_quality)

    def _action_for(g):
        if g == "A+": return "STRONG BUY" if direction == "LONG" else "STRONG SELL"
        if g in ("A", "B+"): return "BUY" if direction == "LONG" else "SELL"
        if g in ("B", "C"): return "WATCH"
        if g == "D": return "WEAK WATCH"
        return "NO TRADE"

    if gates:
        grade, action = "F", "NO TRADE"
    else:
        grade = "F" if total < 35 else "D" if total < 50 else "C" if total < 60 else "B" if total < 70 else "B+" if total < 80 else "A" if total < 90 else "A+"
        # Evidence ceilings: unavailable higher-timeframe context is reflected in the grade.
        ceilings = []
        hourly_count = _num(f.get("trend_1h_bars"))
        if not f.get("trend_1h") or hourly_count is None or hourly_count < 20:
            ceilings.append(("B+", "1H confirmation/history insufficient"))
        if not f.get("trend_15m") or f.get("trend_15m_provisional"):
            ceilings.append(("A", "15M confirmation unavailable/provisional"))
        if _num(f.get("candle_gap_count"), 0) > 0: ceilings.append(("B+", "recent 5m candle gaps"))
        grade_order = ("F", "D", "C", "B", "B+", "A", "A+")
        for cap, why in ceilings:
            if grade_order.index(grade) > grade_order.index(cap):
                grade = cap
                reasons.append("Grade capped: " + why)
        action = _action_for(grade)
    return _result(total, grade, action, direction, reasons, components, not gates, data_quality)

def _result(score, grade, action, direction, reasons, components, gate_pass, data_quality=None):
    return {
        "score": int(score), "grade": grade, "action": action, "direction": direction,
        "components": components, "reasons": reasons, "gates_passed": bool(gate_pass),
        "data_quality": data_quality, "score_is_probability": False,
    }

def candle_pattern_engine(candles, direction="LONG"):
    """Rule-based candle-pattern candidates on completed OHLC bars; not entry signals."""
    rows=list(candles or [])
    if len(rows)<2: return {"detected":[],"status":"INSUFFICIENT_CANDLES","latest_time":None,"notes":["Need at least two completed bars"]}
    c,p=rows[-1],rows[-2]
    try: o,h,l,cl=[float(c[k]) for k in ("open","high","low","close")]; po,ph,pl,pc=[float(p[k]) for k in ("open","high","low","close")]
    except Exception: return {"detected":[],"status":"INVALID_CANDLE","latest_time":None,"notes":["OHLC unavailable"]}
    rng=max(h-l,1e-9); body=abs(cl-o); upper=h-max(o,cl); lower=min(o,cl)-l
    bodyr=body/rng; ur=upper/rng; lr=lower/rng; clv=(cl-l)/rng; bull=cl>o; bear=cl<o
    detected=[]
    if bodyr<=.10 and ur<=.15 and lr<=.15: detected.append("DOJI")
    if bodyr<=.12 and ur<=.12 and lr>=.65: detected.append("DRAGONFLY DOJI")
    if bodyr<=.12 and lr<=.12 and ur>=.65: detected.append("GRAVESTONE DOJI")
    if .04<bodyr<=.35 and lower>=max(body*2,rng*.45) and ur<=.15 and clv>=.60: detected.append("HAMMER CANDIDATE")
    if .04<bodyr<=.35 and upper>=max(body*2,rng*.45) and lr<=.15 and clv<=.40: detected.append("SHOOTING STAR CANDIDATE")
    if .04<bodyr<=.35 and upper>=max(body*2,rng*.45) and lr<=.15 and clv>=.60: detected.append("INVERTED HAMMER CANDIDATE")
    if .04<bodyr<=.35 and lower>=max(body*2,rng*.45) and ur<=.15 and clv<=.40: detected.append("HANGING MAN CANDIDATE")
    if bull and bear is False and pc<po and cl>=po and o<=pc and body>abs(pc-po): detected.append("BULLISH ENGULFING")
    if bear and po<pc and cl<=po and o>=pc and body>abs(pc-po): detected.append("BEARISH ENGULFING")
    if h>ph and l<pl: detected.append("OUTSIDE BAR")
    if h<=ph and l>=pl: detected.append("INSIDE BAR")
    if bull and bodyr>=.85 and ur<=.08 and lr<=.08: detected.append("BULLISH MARUBOZU")
    if bear and bodyr>=.85 and ur<=.08 and lr<=.08: detected.append("BEARISH MARUBOZU")
    if len(rows)>=3:
        a,b,d=rows[-3:]
        try:
            ao,ac=float(a['open']),float(a['close']); bo,bc=float(b['open']),float(b['close']); do,dc=float(d['open']),float(d['close'])
            ar=abs(ac-ao); br=abs(bc-bo)
            if ac<ao and br<=ar*.6 and dc>do and dc>(ao+ac)/2: detected.append("MORNING STAR CANDIDATE")
            if ac>ao and br<=ar*.6 and dc<do and dc<(ao+ac)/2: detected.append("EVENING STAR CANDIDATE")
            # Require rising/falling closes and substantial bodies to reduce false positives.
            if (ac>ao and bc>bo and dc>do and bc>ac and dc>bc and
                abs(ac-ao)>=abs(ao)*0.002 and abs(bc-bo)>=abs(bo)*0.002 and abs(dc-do)>=abs(do)*0.002):
                detected.append("THREE WHITE SOLDIERS CANDIDATE")
            if (ac<ao and bc<bo and dc<do and bc<ac and dc<bc and
                abs(ac-ao)>=abs(ao)*0.002 and abs(bc-bo)>=abs(bo)*0.002 and abs(dc-do)>=abs(do)*0.002):
                detected.append("THREE BLACK CROWS CANDIDATE")
        except Exception: pass
    stamp=c.get("dt"); stamp=stamp.isoformat() if hasattr(stamp,"isoformat") else str(stamp or "UNKNOWN")
    return {"detected":detected,"status":"CANDIDATE — confirmation and context required" if detected else "NO HEURISTIC PATTERN DETECTED","latest_time":stamp,
            "metrics":{"body_pct":round(bodyr*100,1),"upper_wick_pct":round(ur*100,1),"lower_wick_pct":round(lr*100,1),"close_location_pct":round(clv*100,1)},
            "notes":["Patterns evaluated on completed candles only","Pattern alone is never an entry authorization"]}

def breakout_strength_engine(candles, direction="LONG"):
    """Transparent evidence score, not probability. Uses latest bar and 20 prior bars."""
    rows=list(candles or []); direction=str(direction).upper()
    if len(rows)<22: return {"score":None,"label":"INSUFFICIENT HISTORY","components":{},"notes":["Requires 20 prior bars plus latest completed candle"]}
    c=rows[-1]; prior=rows[-21:-1]
    try:
        o,h,l,cl,vol=[float(c[k]) for k in ("open","high","low","close","volume")]
        level=max(float(x["high"]) for x in prior) if direction=="LONG" else min(float(x["low"]) for x in prior)
        avgvol=sum(float(x.get("volume",0) or 0) for x in prior)/20; rvol=vol/avgvol if avgvol>0 else None
        rng=max(h-l,1e-9); bodyp=abs(cl-o)/rng; clv=(cl-l)/rng; favorable=clv if direction=="LONG" else 1-clv
        beyond=((cl-level)/level*100 if direction=="LONG" else (level-cl)/level*100) if level else 0
        crossed=cl>level if direction=="LONG" else cl<level
        comps={"level_distance":round(max(0,min(20,beyond/.25*20))) if crossed else 0,
               "body_strength":round(max(0,min(20,bodyp/.65*20))),"directional_close":round(max(0,min(20,favorable*20))),
               "volume_expansion":round(max(0,min(20,(rvol or 0)/2*20))),
               "range_expansion":10 if rng>sum(float(x["high"])-float(x["low"]) for x in prior[-10:])/10 else 0,
               "retest_hold":10 if (rows[-2]["low"]<=level*1.003 and cl>=level if direction=="LONG" else rows[-2]["high"]>=level*.997 and cl<=level) else 0}
        score=sum(comps.values())
        label=("NO BREAKOUT / FAILED OR UNCONFIRMED" if not crossed else "WEAK" if score<30 else "FRAGILE" if score<50 else "MODERATE" if score<70 else "STRONG" if score<85 else "VERY STRONG")
        return {"score":score,"label":label,"level":round(level,4),"close_beyond_pct":round(beyond,3),"rvol":round(rvol,2) if rvol is not None else None,
                "close_location_pct":round(favorable*100,1),"components":comps,"notes":["Score uses completed candle vs 20-bar level","Heuristic evidence score, not win probability"]}
    except Exception as exc: return {"score":None,"label":"CALCULATION UNAVAILABLE","components":{},"notes":[str(exc)]}
