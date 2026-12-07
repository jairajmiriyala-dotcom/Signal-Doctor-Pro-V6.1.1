# ============================================================
# SIGNAL DOCTOR PRO V5.4 — ML Behaviour Intelligence + Lifecycle Integrity (Validation ≠ Final Outcome)
# ============================================================

import csv
import gzip
import json
import math
import os
import shutil
import time as _time
import threading
import traceback
import hashlib
import sqlite3
from datetime import datetime, time, timedelta, timezone
from pathlib import Path
from urllib.parse import quote

import requests

# Firebase configuration is supplied in source code (not exposed in the MORE UI).
# Fill these values before building the APK; leave blank to use the encrypted local vault.
FIREBASE_PROJECT_ID = 'signal-doctor-pro-7adcb'
FIREBASE_WEB_API_KEY = ''  # Configure through secure environment/vault; original key omitted from package
# Testing backend endpoints; configure after deploying Firebase Functions.
ADMIN_OVERVIEW_URL = ""

# Embedded signal-quality engine (standalone; no companion module needed)
"""
Signal Doctor Pro — Signal Quality Engine (standalone integration module)
Python 3 compatible; no Kivy dependency.

Scoring is a heuristic ranking system, NOT a probability of profit.
Call evaluate_signal(features) with normalized market features.
"""

# --- 5-minute-scale thresholds (V3.1: previous values were daily-scale) ---
ATR_MIN_PCT = 0.05          # 5m ATR below this = dead/illiquid
ATR_MAX_PCT = 1.50          # 5m ATR above this = disorderly
ATR_WARN_PCT = 0.80         # guardrail: elevated 5m volatility
EXTENSION_GATE_PCT = 2.0    # hard gate: distance from EMA20
EXTENSION_WARN_PCT = 1.0    # guardrail: late-entry risk
MIN_5M_TURNOVER = 200000.0  # avg 5m traded value (Rs) for liquidity_ok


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


def _bool(value):
    if isinstance(value, str):
        return value.strip().lower() in ("1", "true", "yes", "y", "confirmed", "bullish", "bearish")
    return bool(value)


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


# --- Candle-derived feature integration for Signal Doctor Pro ---
def _ema(values, period):
    """EMA with SMA seed and finite-value protection."""
    if period <= 0 or not values or len(values) < period:
        return None
    vals = []
    for v in values:
        n = _num(v)
        if n is None: return None
        vals.append(n)
    alpha = 2.0 / (period + 1.0)
    out = sum(vals[:period]) / period
    for value in vals[period:]:
        out = alpha * value + (1.0 - alpha) * out
    return out


def _ema_series(values, period):
    """Aligned EMA series with leading None values before SMA seed."""
    if period <= 0 or not values or len(values) < period: return []
    vals = [_num(v) for v in values]
    if any(v is None for v in vals): return []
    alpha = 2.0 / (period + 1.0)
    seed = sum(vals[:period]) / period
    out = [None] * (period - 1) + [seed]
    current = seed
    for value in vals[period:]:
        current = alpha * value + (1.0 - alpha) * current
        out.append(current)
    return out


def _macd(values, fast=12, slow=26, signal_period=9):
    """MACD line, signal line and histogram; direction is based on histogram."""
    if fast <= 0 or slow <= fast or signal_period <= 0 or len(values) < slow + signal_period:
        return None
    fast_ema, slow_ema = _ema_series(values, fast), _ema_series(values, slow)
    lines = [f - sl for f, sl in zip(fast_ema, slow_ema) if f is not None and sl is not None]
    if len(lines) < signal_period: return None
    signal_line = _ema(lines, signal_period)
    macd_line = lines[-1]
    if signal_line is None: return None
    return {"line": macd_line, "signal": signal_line, "histogram": macd_line - signal_line}


def _rsi(values, period=14):
    """Wilder RSI using seed averages then Wilder smoothing."""
    if period <= 0 or not values or len(values) < period + 1:
        return None
    vals = [_num(v) for v in values]
    if any(v is None for v in vals): return None
    changes = [vals[i] - vals[i-1] for i in range(1, len(vals))]
    gains = [max(x, 0.0) for x in changes]
    losses = [max(-x, 0.0) for x in changes]
    avg_gain = sum(gains[:period]) / period
    avg_loss = sum(losses[:period]) / period
    for g, loss in zip(gains[period:], losses[period:]):
        avg_gain = (avg_gain * (period - 1) + g) / period
        avg_loss = (avg_loss * (period - 1) + loss) / period
    if avg_loss == 0:
        return 100.0 if avg_gain > 0 else 50.0
    if avg_gain == 0: return 0.0
    return 100.0 - 100.0 / (1.0 + avg_gain / avg_loss)


def aggregate_1m_candles(candles, bucket_minutes=5, now_ref=None):
    """Aggregate validated 1-minute bars into complete NSE-open-aligned buckets."""
    now_ref = now_ref or now_ist()
    valid, seen = [], set()
    for c in candles or []:
        try:
            dt = c.get("dt")
            if not isinstance(dt, datetime): 
                dt = parse_iso_timestamp(c.get("timestamp", ""))
            dt = dt.replace(tzinfo=IST) if dt.tzinfo is None else dt.astimezone(IST)
            o, h, lo, cl, vol = (float(c[k]) for k in ("open", "high", "low", "close", "volume"))
            if not all(math.isfinite(x) for x in (o,h,lo,cl,vol)) or min(o,h,lo,cl)<=0 or vol<0 or h<max(o,cl,lo) or lo>min(o,cl):
                continue
            if dt in seen: continue
            seen.add(dt)
            valid.append({"timestamp":c.get("timestamp",dt.isoformat()),"dt":dt,"open":o,"high":h,"low":lo,"close":cl,"volume":vol})
        except Exception:
            continue
    valid.sort(key=lambda x:x["dt"])
    grouped={}
    for c in valid:
        minutes_from_open=(c["dt"].hour*60+c["dt"].minute)-555
        if minutes_from_open<0: continue
        bucket=minutes_from_open//bucket_minutes
        grouped.setdefault((c["dt"].date(),bucket),[]).append(c)
    out=[]
    for key in sorted(grouped):
        bars=sorted(grouped[key],key=lambda x:x["dt"])
        if not bars:
            continue
        # Keep observed evidence even when one or more 1m bars are missing.
        # The bar is explicitly marked incomplete; callers must not treat its
        # open/close as complete-session evidence, but its observed high/low
        # can still reveal a possible level touch that must not be silently lost.
        start=bars[0]["dt"].replace(minute=(bars[0]["dt"].minute//bucket_minutes)*bucket_minutes)
        # Bucket boundaries are NSE-open aligned, not wall-clock multiples.
        bucket_start_minute = 555 + key[1] * bucket_minutes
        start = bars[0]["dt"].replace(hour=bucket_start_minute//60, minute=bucket_start_minute%60, second=0, microsecond=0)
        if start+timedelta(minutes=bucket_minutes)>now_ref:
            continue
        observed_minutes = {x["dt"].replace(second=0,microsecond=0) for x in bars}
        expected_minutes = {start+timedelta(minutes=i) for i in range(bucket_minutes)}
        missing = sorted(x.isoformat() for x in expected_minutes-observed_minutes)
        complete = not missing and len(bars)==bucket_minutes
        out.append({"timestamp":start.isoformat(),"dt":start,"open":bars[0]["open"],
                    "high":max(x["high"] for x in bars),"low":min(x["low"] for x in bars),
                    "close":bars[-1]["close"],"volume":sum(x["volume"] for x in bars),
                    "source":"AGGREGATED_1M","is_complete":complete,
                    "observed_1m_count":len(bars),"missing_1m_timestamps":missing,
                    "evidence_quality":"COMPLETE" if complete else "PARTIAL_1M_EVIDENCE"})
    return out


def _aggregate_candles(candles, bucket_minutes):
    """Aggregate only complete 5m groups; do not promote partial bars."""
    grouped = {}
    for c in candles:
        dt = c.get("dt")
        if dt is None: continue
        bucket = ((dt.hour * 60 + dt.minute) - 555) // bucket_minutes  # anchored to NSE 09:15 open
        grouped.setdefault((dt.date(), bucket), []).append(c)
    expected = max(1, bucket_minutes // 5)
    out = []
    for key in sorted(grouped):
        rows = sorted(grouped[key], key=lambda c: c["dt"])
        if len(rows) != expected: continue
        if any((rows[i]["dt"] - rows[i-1]["dt"]).total_seconds() != 300
               for i in range(1, len(rows))): continue
        out.append({"open": rows[0]["open"], "high": max(x["high"] for x in rows),
                   "low": min(x["low"] for x in rows), "close": rows[-1]["close"],
                   "volume": sum(x.get("volume", 0) for x in rows), "dt": rows[-1]["dt"]})
    return out


def _trend_label(candles, fast=9, slow=20):
    closes = [_num(c.get("close")) for c in candles]
    closes = [x for x in closes if x is not None and x > 0]
    if len(closes) < slow: return ""
    efast, eslow = _ema(closes[-120:], fast), _ema(closes[-120:], slow)
    if efast is None or eslow is None: return ""
    if efast > eslow: return "BULL"
    if efast < eslow: return "BEAR"
    return "NEUTRAL"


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


def unified_trade_decision(direction, mtf_bull, mtf_bear, breakout, retest, conflicts=None, quality_score=None, entry_score=None, data_fresh=None, freshness_note=None):
    """Unified evidence verdict with hard stale-data protection. Scores are heuristics, never probabilities."""
    direction = str(direction or "MIXED / SIDEWAYS").upper()
    conflicts = list(conflicts or [])
    reasons = []
    # V3.5: stale/unknown freshness is a hard stand-down gate, not a score penalty.
    if data_fresh is not True:
        note = str(freshness_note or ("Market data is stale" if data_fresh is False else "Data freshness was not verified"))
        reasons.append("HARD BLOCK: " + note)
        return {"decision":"WAIT — STALE / UNVERIFIED DATA", "reasons":reasons, "eligible":False, "hard_block":"DATA_FRESHNESS", "data_fresh":data_fresh}
    if direction not in ("BULLISH", "BEARISH"):
        return {"decision":"WAIT — DIRECTION UNRESOLVED", "reasons":["Directional evidence is not decisive"], "eligible":False}
    if mtf_bull and mtf_bear:
        reasons.append(f"Timeframe conflict: {mtf_bull} bullish vs {mtf_bear} bearish")
    if conflicts:
        reasons.extend(conflicts)
    if not breakout: reasons.append("Breakout confirmation missing")
    if not retest: reasons.append("Retest confirmation missing")
    if quality_score is not None and quality_score < 50: reasons.append(f"Technical setup quality weak ({quality_score}/100)")
    if entry_score is not None and entry_score < 50: reasons.append(f"Entry readiness weak ({entry_score}/100)")
    if mtf_bull and mtf_bear:
        decision = "WAIT — MULTI-TIMEFRAME CONFLICT"
    elif conflicts:
        decision = "WAIT — EVIDENCE CONFLICT"
    elif not breakout or not retest:
        decision = "WAIT — BREAKOUT / RETEST NOT CONFIRMED"
    elif (quality_score is not None and quality_score < 50) or (entry_score is not None and entry_score < 50):
        decision = "REJECT — SETUP QUALITY INSUFFICIENT"
    else:
        decision = f"TRADE-ELIGIBLE CANDIDATE — {direction}"
    return {"decision":decision, "reasons":reasons or ["Required evidence checks passed"], "eligible":decision.startswith("TRADE-ELIGIBLE")}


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


def features_from_5m_candles(signal, candles, hourly_candles=None):
    """Derive guarded 5m features and optional independently-fetched hourly context."""
    rows_by_dt = {}
    duplicate_count = 0
    for c in candles or []:
        try:
            vals = [_num(c.get(k)) for k in ("open", "high", "low", "close", "volume")]
            dt = c.get("dt")
            if any(v is None for v in vals) or not isinstance(dt, datetime): continue
            dt = dt.replace(tzinfo=IST) if dt.tzinfo is None else dt.astimezone(IST)
            o, h, lo, cl, vol = vals
            if min(o, h, lo, cl) <= 0 or vol < 0 or h < max(o, cl, lo) or lo > min(o, cl): continue
            row = dict(c, dt=dt, open=o, high=h, low=lo, close=cl, volume=vol)
            if dt in rows_by_dt: duplicate_count += 1
            rows_by_dt[dt] = row  # last valid row for a duplicate timestamp wins
        except Exception: continue
    rows = sorted(rows_by_dt.values(), key=lambda c: c["dt"])
    # Upstox candle timestamps mark candle start; exclude a still-forming 5m bar.
    if rows:
        last_dt = rows[-1]["dt"]
        now_ref = datetime.now(last_dt.tzinfo) if last_dt.tzinfo else datetime.now()
        closed_rows = [c for c in rows if c["dt"] + timedelta(minutes=5) <= now_ref]
    else:
        closed_rows = []
    direction = str(signal.get("direction", "LONG")).upper()
    if direction not in ("LONG", "SHORT"): direction = "LONG"
    warnings = []
    if duplicate_count: warnings.append(f"Removed {duplicate_count} duplicate timestamp candle(s)")
    # V8.4 adaptive evidence: do not abort all feature extraction merely because
    # MACD(12,26,9) is not mature. Basic candle/EMA/RSI/VWAP features are computed
    # independently; each indicator remains None until its own history gate passes.
    rows = closed_rows
    if len(rows) < 3:
        warnings.append(f"Insufficient completed candles: {len(rows)}; minimum 3 for basic candle behaviour")
        return {"symbol": signal.get("stock"), "direction": direction,
                "price": rows[-1]["close"] if rows else None, "data_fresh": False,
                "liquidity_ok": False, "rr_t1": _rr_t1(signal), "feature_warnings": warnings,
                "candles_valid": len(rows), "data_quality": 0,
                "ml_behaviour": {"score": None, "coverage_pct": 0, "behaviour": "INSUFFICIENT_EVIDENCE", "direction": direction, "is_probability": False},
                "candlestick_patterns": candle_pattern_engine(rows, direction), "breakout_strength": breakout_strength_engine(rows, direction),
                "last_candle_time": rows[-1]["dt"].isoformat() if rows else "UNAVAILABLE", "data_age_minutes": None}
    if len(rows) < 35:
        warnings.append(f"MACD unavailable: {len(rows)} completed candles; requires 35 for MACD(12,26,9). Other features remain eligible.")
    candle_patterns = candle_pattern_engine(rows, direction)
    breakout_strength = breakout_strength_engine(rows, direction)
    closes = [c["close"] for c in rows]
    price = closes[-1]
    e9, e20 = _ema(closes[-120:], 9), _ema(closes[-120:], 20)
    e50 = _ema(closes[-120:], 50) if len(closes) >= 50 else None
    if e50 is None:
        warnings.append("EMA50 unavailable: early-session trend uses EMA9/EMA20")
    rsi = _rsi(closes[-100:], 14)
    macd_data = _macd(closes[-100:], 12, 26, 9)
    macd_hist = macd_data["histogram"] if macd_data else None
    macd_confirmed = (macd_hist is not None and
                      (macd_hist > 0 if direction == "LONG" else macd_hist < 0))
    vol_sum = sum(c["volume"] for c in rows)
    vwap = (sum(((c["high"]+c["low"]+c["close"])/3)*c["volume"] for c in rows) / vol_sum) if vol_sum > 0 else None
    prior_vols = [c["volume"] for c in rows[-21:-1]]
    avg_vol = sum(prior_vols)/len(prior_vols) if len(prior_vols) == 20 else None
    rvol = rows[-1]["volume"] / avg_vol if avg_vol and avg_vol > 0 else None
    t15bars, intraday_hourly = _aggregate_candles(rows, 15), _aggregate_candles(rows, 60)
    # V3.1: a 15M trend needs 20 bars (5 hours) for EMA9/20. Before that, a clearly
    # labelled provisional EMA3/8 reading is used so the field is not empty all morning.
    t15 = _trend_label(t15bars, 9, 20)
    t15_provisional = False
    if not t15 and len(t15bars) >= 8:
        t15 = _trend_label(t15bars, 3, 8)
        t15_provisional = bool(t15)
    hourly_rows = []
    for c in hourly_candles or []:
        try:
            vals = [_num(c.get(k)) for k in ("open", "high", "low", "close", "volume")]
            dt = c.get("dt")
            if not isinstance(dt, datetime) or any(v is None for v in vals): continue
            dt = dt.replace(tzinfo=IST) if dt.tzinfo is None else dt.astimezone(IST)
            o, h, lo, cl, vol = vals
            if min(o, h, lo, cl) <= 0 or vol < 0 or h < max(o, cl, lo) or lo > min(o, cl): continue
            hourly_rows.append(dict(c, dt=dt, open=o, high=h, low=lo, close=cl, volume=vol))
        except Exception: continue
    if hourly_rows:
        hourly_now = datetime.now(IST)
        hourly_rows = [c for c in hourly_rows if c["dt"] + timedelta(hours=1) <= hourly_now]
    hourly_rows.sort(key=lambda c: c["dt"])
    hourly_dedup = {}
    for c in hourly_rows: hourly_dedup[c["dt"]] = c
    hourly_rows = [hourly_dedup[dt] for dt in sorted(hourly_dedup)]
    if hourly_rows:
        t60bars, hourly_source = hourly_rows, "HISTORICAL"
    else:
        t60bars, hourly_source = intraday_hourly, "INTRADAY_FALLBACK"
    if hourly_source == "HISTORICAL":
        t60 = _trend_label(t60bars, 9, 20)
        if not t60 and len(t60bars) >= 5: t60 = _trend_label(t60bars, 3, 5)  # provisional fallback
    else:
        t60 = _trend_label(t60bars, 3, 5)
    hourly_bar_count = len(t60bars)
    hourly_context = hourly_pattern_context(t60bars, direction, hourly_source)
    t5 = ("BULL" if e9 > e20 else "BEAR" if e9 < e20 else "NEUTRAL") if e9 is not None and e20 is not None else None
    prior = rows[-21:-1]
    breakout_level = ((max(c["high"] for c in prior) if direction == "LONG" else min(c["low"] for c in prior)) if len(prior) >= 10 else None)
    breakout = (price > breakout_level if direction == "LONG" else price < breakout_level) if breakout_level is not None else None
    # Sequential retest: breakout -> pullback touch -> latest-candle directional confirmation.
    retest = False
    retest_level = None
    retest_base = rows[-26:-6]
    retest_seq = rows[-6:-1]  # five completed bars before the latest candle
    if len(retest_base) == 20 and len(retest_seq) >= 4:
        retest_level = (max(c["high"] for c in retest_base) if direction == "LONG"
                        else min(c["low"] for c in retest_base))
        breakout_bars = retest_seq[:2]
        pullback_bars = retest_seq[2:4]
        crossed = any(c["close"] > retest_level if direction == "LONG"
                      else c["close"] < retest_level for c in breakout_bars)
        touched = any(c["low"] <= retest_level * 1.003 if direction == "LONG"
                      else c["high"] >= retest_level * 0.997 for c in pullback_bars)
        held = price >= retest_level if direction == "LONG" else price <= retest_level
        retest = bool(crossed and touched and held)
    trs = []
    for idx in range(max(1, len(rows)-14), len(rows)):
        c = rows[idx]; prev_close = rows[idx-1]["close"]
        trs.append(max(c["high"]-c["low"], abs(c["high"]-prev_close), abs(c["low"]-prev_close)))
    atr_pct = sum(trs)/len(trs)/price*100 if trs and price > 0 else None
    # Latest completed candle feature vector. Direction-normalized evidence is
    # advisory and deliberately does not override the existing validation grade.
    last_bar = rows[-1]
    bar_range = max(last_bar["high"] - last_bar["low"], 1e-12)
    body_pct = abs(last_bar["close"] - last_bar["open"]) / bar_range * 100.0
    upper_wick_pct = (last_bar["high"] - max(last_bar["open"], last_bar["close"])) / bar_range * 100.0
    lower_wick_pct = (min(last_bar["open"], last_bar["close"]) - last_bar["low"]) / bar_range * 100.0
    momentum_now = (last_bar["close"] / rows[-2]["close"] - 1.0) * 100.0 if len(rows) >= 2 and rows[-2]["close"] else None
    momentum_prev = (rows[-2]["close"] / rows[-3]["close"] - 1.0) * 100.0 if len(rows) >= 3 and rows[-3]["close"] else None
    prev_e9 = _ema(closes[-121:-1], 9) if len(closes) >= 10 else None
    prev_e20 = _ema(closes[-121:-1], 20) if len(closes) >= 21 else None
    ml_features = {
        "body_pct": body_pct, "upper_wick_pct": upper_wick_pct, "lower_wick_pct": lower_wick_pct,
        "close_position_pct": ((price - last_bar["low"]) / bar_range) * 100.0, "momentum_pct": momentum_now,
        "momentum_acceleration_pct": (momentum_now - momentum_prev) if momentum_now is not None and momentum_prev is not None else None,
        "volume_ratio20": rvol,
        "ema9_slope_pct": ((e9 / prev_e9 - 1.0) * 100.0) if prev_e9 else None,
        "ema20_slope_pct": ((e20 / prev_e20 - 1.0) * 100.0) if prev_e20 else None,
        "close_vs_ema9_pct": ((price / e9 - 1.0) * 100.0) if e9 else None,
        "close_vs_ema20_pct": ((price / e20 - 1.0) * 100.0) if e20 else None,
        "consecutive_bullish": sum(1 for c in reversed(rows) if c["close"] > c["open"]),
        "consecutive_bearish": sum(1 for c in reversed(rows) if c["close"] < c["open"]),
        "atr14_pct": atr_pct,
    }
    # Consecutive counts must stop at the first opposite/doji candle.
    for key, predicate in (("consecutive_bullish", lambda c: c["close"] > c["open"]), ("consecutive_bearish", lambda c: c["close"] < c["open"])):
        count = 0
        for c in reversed(rows):
            if not predicate(c): break
            count += 1
        ml_features[key] = count
    ml_snapshot = ml_candle_behaviour(ml_features, direction)
    ml_prediction = ml_predict_outcome(ml_features)
    extension = abs(price/e20 - 1)*100 if e20 and e20 > 0 else None
    cr = max(0.01, rows[-1]["high"] - rows[-1]["low"])
    clv = max(0.0, min(1.0, (price - rows[-1]["low"]) / cr))
    fresh = False
    age = None
    try:
        dt = rows[-1]["dt"]
        now = datetime.now(dt.tzinfo) if dt.tzinfo else datetime.now()
        age = now - dt
        fresh = dt.date() == now.date() and timedelta(minutes=-2) <= age < timedelta(minutes=20)
    except Exception:
        warnings.append("Last candle timestamp invalid")
    recent_rows = rows[-21:]
    candle_gap_count = sum(1 for i in range(1, len(recent_rows))
                         if recent_rows[i]["dt"].date() == recent_rows[i-1]["dt"].date()
                         and (recent_rows[i]["dt"] - recent_rows[i-1]["dt"]).total_seconds() > 300)
    if candle_gap_count: warnings.append(f"Recent 5m history contains {candle_gap_count} gap(s)")
    if rvol is None: warnings.append("RVOL baseline unavailable")
    if not t15: warnings.append("15M trend unavailable: fewer than 8 completed aggregate candles")
    elif t15_provisional: warnings.append("15M trend provisional (EMA3/EMA8): fewer than 20 aggregate candles")
    if not t60: warnings.append(f"1H trend unavailable: only {hourly_bar_count} valid hourly candles")
    elif hourly_bar_count < 20: warnings.append(f"1H trend provisional: only {hourly_bar_count} candles from {hourly_source}; grade capped")
    if vwap is None: warnings.append("VWAP unavailable: volume missing/zero")
    if not fresh: warnings.append("Data stale or outside current session")
    liquidity_ok = bool(avg_vol and avg_vol > 0 and avg_vol * price >= MIN_5M_TURNOVER)
    if avg_vol and avg_vol > 0 and not liquidity_ok:
        warnings.append(f"Low turnover: avg 5m traded value Rs {avg_vol * price:,.0f} < Rs {MIN_5M_TURNOVER:,.0f}")
    return {
        "symbol": signal.get("stock"), "direction": direction, "price": price,
        "ema9": e9, "ema20": e20, "ema50": e50, "vwap": vwap, "rsi": rsi,
        "macd_confirmed": macd_confirmed, "macd_histogram": macd_hist, "rvol": rvol,
        "breakout_confirmed": breakout if breakout is not None else None, "retest_confirmed": bool(retest) if len(rows) >= 26 else None,
        "breakout_level": breakout_level, "retest_level": retest_level,
        "trend_1h": t60, "trend_1h_bars": hourly_bar_count, "trend_1h_source": hourly_source,
        "trend_1h_strength": hourly_context.get("strength"),
        "trend_1h_alignment": hourly_context.get("alignment"),
        "trend_1h_structure": hourly_context.get("structure"),
        "trend_1h_ema20": hourly_context.get("ema20"),
        "trend_1h_ema50": hourly_context.get("ema50"),
        "trend_1h_slope_pct": hourly_context.get("ema20_slope_pct"),
        "trend_1h_rsi14": hourly_context.get("rsi14"),
        "trend_15m": t15, "trend_15m_provisional": t15_provisional, "trend_5m": t5,
        "rr_t1": _rr_t1(signal), "candle_close_location": clv,
        "data_fresh": fresh, "liquidity_ok": liquidity_ok,
        "atr_pct": atr_pct, "extension_pct": extension,
        "candles_valid": len(rows), "candle_gap_count": candle_gap_count,
        "last_candle_time": rows[-1]["dt"].isoformat() if rows else "UNAVAILABLE",
        "data_age_minutes": round(age.total_seconds()/60, 2) if rows and isinstance(age, timedelta) else None,
        "data_quality": None, "feature_warnings": warnings,
        "ml_behaviour": ml_snapshot, "ml_prediction": ml_prediction,
        "candlestick_patterns": candle_patterns, "breakout_strength": breakout_strength,
    }


def _rr_t1(signal):
    try:
        entry, sl, t1 = (float(signal[k]) for k in ("entry", "sl", "t1"))
        risk = abs(entry-sl)
        return abs(t1-entry)/risk if risk > 0 else None
    except Exception:
        return None


from kivy.app import App
from kivy.base import ExceptionManager, ExceptionHandler
from kivy.clock import Clock
from kivy.core.clipboard import Clipboard
from kivy.core.window import Window
from kivy.effects.scroll import ScrollEffect
from kivy.graphics import Color, Line, Rectangle, RoundedRectangle, Mesh
from kivy.metrics import dp
from kivy.uix.boxlayout import BoxLayout
from kivy.uix.button import Button
from kivy.uix.gridlayout import GridLayout
from kivy.uix.label import Label
from kivy.uix.screenmanager import FadeTransition, NoTransition, Screen, ScreenManager
from kivy.uix.scrollview import ScrollView
from kivy.uix.textinput import TextInput
from kivy.uix.widget import Widget
from kivy.uix.popup import Popup
from kivy.uix.filechooser import FileChooserListView
from kivy.utils import escape_markup, get_color_from_hex

APP_TITLE = "SIGNAL DOCTOR PRO V5.4.18 — ACCOUNT ISOLATION + UI SECURITY PATCH"

try:
    from android.storage import app_storage_path
    BASE_DIR = Path(app_storage_path())
except Exception:
    BASE_DIR = Path(__file__).resolve().parent
BASE_DIR.mkdir(parents=True, exist_ok=True)

TOKEN_FILE = BASE_DIR / "signal_doctor_upstox_token.enc"
TOKEN_KEY_FILE = BASE_DIR / "signal_doctor_token.key"
CREDENTIAL_VAULT_FILE = BASE_DIR / "signal_doctor_credentials.vault"
AUTH_SESSION_FILE = BASE_DIR / "signal_doctor_firebase_session.enc"
LEGACY_TOKEN_FILE = BASE_DIR / "signal_doctor_upstox_token.txt"
SIGNALS_FILE = BASE_DIR / "signal_doctor_active_signals.json"
SIGNALS_BACKUP = BASE_DIR / "signal_doctor_active_signals.json.bak"
SETTINGS_FILE = BASE_DIR / "signal_doctor_settings.json"
JOURNAL_FILE = BASE_DIR / "signal_doctor_journal.csv"
CANDLE_TRACK_FILE = BASE_DIR / "signal_doctor_5m_evidence.json"
CANDLE_1M_TRACK_FILE = BASE_DIR / "signal_doctor_1m_sequence_evidence.json"
SEQUENCE_DATASET_FILE = BASE_DIR / "signal_doctor_sequence_outcomes.csv"
SEQUENCE_REJECTIONS_FILE = BASE_DIR / "signal_doctor_sequence_rejections.csv"
BACKEND_DB_FILE = BASE_DIR / "signal_doctor_backend.db"
BACKEND_SCHEMA_VERSION = 1
SEQUENCE_MODEL_DIR = BASE_DIR / "sequence_models"
INSTRUMENTS_FILE = BASE_DIR / "upstox_nse_instruments.json.gz"
CRASH_LOG_FILE = BASE_DIR / "signal_doctor_crash_log.txt"
CRASH_LOG_MAX_BYTES = 512 * 1024

# Local private data is namespaced by the authenticated Firebase UID.
# Firebase configuration and the encrypted auth-session vault remain device-global.
USER_DATA_DIR = None
USER_TOKEN_KEY_FILE = BASE_DIR / "signal_doctor_token.key"

def activate_user_storage(firebase_uid):
    """Switch every user-owned local artifact to an isolated UID namespace.

    No legacy shared files are auto-imported: their original owner cannot be
    established safely. They remain untouched in BASE_DIR for manual recovery.
    """
    uid = str(firebase_uid or "").strip()
    if not uid:
        raise RuntimeError("Cannot activate local storage without a Firebase UID.")
    digest = hashlib.sha256(uid.encode("utf-8")).hexdigest()[:32]
    user_dir = BASE_DIR / "accounts" / digest
    user_dir.mkdir(parents=True, exist_ok=True)
    try:
        os.chmod(user_dir, 0o700)
    except Exception:
        pass
    global USER_DATA_DIR, USER_TOKEN_KEY_FILE, TOKEN_FILE, LEGACY_TOKEN_FILE
    global SIGNALS_FILE, SIGNALS_BACKUP, SETTINGS_FILE, JOURNAL_FILE
    global CANDLE_TRACK_FILE, CANDLE_1M_TRACK_FILE, SEQUENCE_DATASET_FILE
    global SEQUENCE_REJECTIONS_FILE, BACKEND_DB_FILE, SEQUENCE_MODEL_DIR
    USER_DATA_DIR = user_dir
    USER_TOKEN_KEY_FILE = user_dir / "signal_doctor_token.key"
    TOKEN_FILE = user_dir / "signal_doctor_upstox_token.enc"
    LEGACY_TOKEN_FILE = user_dir / "signal_doctor_upstox_token.txt"
    SIGNALS_FILE = user_dir / "signal_doctor_active_signals.json"
    SIGNALS_BACKUP = user_dir / "signal_doctor_active_signals.json.bak"
    SETTINGS_FILE = user_dir / "signal_doctor_settings.json"
    JOURNAL_FILE = user_dir / "signal_doctor_journal.csv"
    CANDLE_TRACK_FILE = user_dir / "signal_doctor_5m_evidence.json"
    CANDLE_1M_TRACK_FILE = user_dir / "signal_doctor_1m_sequence_evidence.json"
    SEQUENCE_DATASET_FILE = user_dir / "signal_doctor_sequence_outcomes.csv"
    SEQUENCE_REJECTIONS_FILE = user_dir / "signal_doctor_sequence_rejections.csv"
    BACKEND_DB_FILE = user_dir / "signal_doctor_backend.db"
    SEQUENCE_MODEL_DIR = user_dir / "sequence_models"
    SEQUENCE_MODEL_DIR.mkdir(parents=True, exist_ok=True)
    return user_dir

NSE_INSTRUMENTS_URL = "https://assets.upstox.com/market-quote/instruments/exchange/NSE.json.gz"
INTRADAY_URL = "https://api.upstox.com/v3/historical-candle/intraday/{instrument_key}/minutes/1"
INTRADAY_1M_URL = INTRADAY_URL  # master feed: 1-minute OHLCV
HISTORICAL_HOURLY_URL = "https://api.upstox.com/v3/historical-candle/{instrument_key}/hours/1/{to_date}/{from_date}"
HISTORICAL_1M_URL = "https://api.upstox.com/v3/historical-candle/{instrument_key}/minutes/1/{to_date}/{from_date}"
LTP_URL = "https://api.upstox.com/v3/market-quote/ltp"

IST = timezone(timedelta(hours=5, minutes=30), name="IST")
AUTO_REFRESH_SECONDS = 300
REQUEST_TIMEOUT = 20

MARKET_OPEN_TEXT = "MARKET OPEN — LIVE REVIEW"
MARKET_CLOSED_TEXT = "MARKET CLOSED — LAST CANDLE REVIEW"

# NSE trading holidays (YYYY-MM-DD). Populated from settings key "holidays"
# in signal_doctor_settings.json; edit that list each year.
NSE_HOLIDAYS = set()


# ------------------------------------------------------------
# Helpers
# ------------------------------------------------------------

def safe_float(value, default=0.0):
    try:
        v = float(str(value).strip().replace("%", "").replace(",", ""))
    except Exception:
        return default
    return v if math.isfinite(v) else default


def is_price_on_tick(price, tick_size, tolerance=1e-6):
    p = safe_float(price, 0.0)
    tick = safe_float(tick_size, 0.0)
    if p <= 0 or tick <= 0:
        return False
    return abs(p / tick - round(p / tick)) <= tolerance


def now_ist():
    return datetime.now(IST)


def now_text():
    return now_ist().strftime("%Y-%m-%d %H:%M:%S")


def fmt(value):
    return f"{value:.2f}"


def clamp(value, low=1.0, high=99.0):
    return round(max(low, min(high, value)), 1)


def body_size(c):
    return abs(c["close"] - c["open"])


def candle_range(c):
    return max(0.01, c["high"] - c["low"])


def is_green(c):
    return c["close"] > c["open"]


def is_red(c):
    return c["close"] < c["open"]


def is_trading_day(n=None):
    n = n or now_ist()
    return n.weekday() < 5 and n.strftime("%Y-%m-%d") not in NSE_HOLIDAYS


def in_market_hours():
    n = now_ist()
    return is_trading_day(n) and time(9, 15) <= n.time() <= time(15, 30)


def in_refresh_window():
    """Auto-refresh window: includes a 15-minute grace period after the close so the
    final 15:25 bar (complete at 15:30:00) is captured for the EOD audit."""
    n = now_ist()
    return is_trading_day(n) and time(9, 15) <= n.time() <= time(15, 45)


def market_state(last_candle_dt=None):
    n = now_ist()
    fresh = True
    if last_candle_dt is not None:
        age = n - last_candle_dt
        fresh = (last_candle_dt.date() == n.date()
                 and -timedelta(minutes=2) <= age < timedelta(minutes=20))
    return MARKET_OPEN_TEXT if (in_market_hours() and fresh) else MARKET_CLOSED_TEXT


_STORAGE_LOCK = threading.RLock()


def atomic_write(path, text):
    with _STORAGE_LOCK:
        tmp = path.with_name(path.name + ".tmp")
        if isinstance(text, (bytes, bytearray)):
            with tmp.open("wb") as h:
                h.write(bytes(text))
                h.flush()
                os.fsync(h.fileno())
        else:
            with tmp.open("w", encoding="utf-8") as h:
                h.write(str(text))
                h.flush()
                os.fsync(h.fileno())
        os.replace(tmp, path)


def http_get(url, retries=3, **kw):
    delay = 1.0
    for attempt in range(retries):
        last = attempt == retries - 1
        try:
            r = requests.get(url, **kw)
            code = getattr(r, "status_code", 200)
            if code in (429, 500, 502, 503, 504) and not last:
                wait = delay
                try:
                    ra = float((getattr(r, "headers", None) or {}).get("Retry-After", ""))
                    if ra > 0:
                        wait = min(ra, 30.0)
                except (TypeError, ValueError):
                    pass
                _time.sleep(wait)
                delay *= 2
                continue
            r.raise_for_status()
            return r
        except (requests.ConnectionError, requests.Timeout):
            if last:
                raise
            _time.sleep(delay)
            delay *= 2
    raise RuntimeError("HTTP retries exhausted")


# Signal Lifecycle V1: validation snapshots are never terminal outcomes.
LIFECYCLE_VERSION = "1.0"
FINAL_OUTCOMES = {"T1_HIT", "T2_HIT", "SL_HIT", "EXPIRED_NO_ENTRY", "FINALIZED"}

def lifecycle_defaults(signal):
    signal.setdefault("lifecycle_version", LIFECYCLE_VERSION)
    signal.setdefault("validation_state", "NOT_VALIDATED")
    signal.setdefault("tracking_state", "NOT_STARTED")
    signal.setdefault("session_state", "IN_SESSION")
    signal.setdefault("audit_state", "NOT_DUE")
    signal.setdefault("final_outcome", "")
    signal.setdefault("is_finalized", False)
    signal.setdefault("finalized_at", "")
    signal.setdefault("setup_state", "UNASSESSED")
    signal.setdefault("execution_state", "NOT_TRIGGERED")
    signal.setdefault("lifecycle_events", [])
    return signal

def lifecycle_event(signal, event_type, detail=None, event_time=None):
    lifecycle_defaults(signal)
    event = {"event_type": str(event_type), "event_time": event_time or now_text(),
              "detail": detail or {}}
    events = signal.setdefault("lifecycle_events", [])
    # Idempotent for same event type/time; distinct events remain append-only.
    if not events or events[-1] != event:
        events.append(event)
    return event

def lifecycle_finalized(signal):
    return bool(signal.get("is_finalized"))


def canonical_validation_state(report):
    """Classify a validation snapshot; never finalizes the signal."""
    verdict = str(report.get("verdict", "") or "").upper()
    status = str(report.get("status", "") or "").upper()
    if "INVALIDATED" in verdict or "INVALIDATED" in status or "STOP BREACHED BEFORE ENTRY" in verdict:
        return "SETUP_INVALIDATED_BEFORE_ENTRY"
    if report.get("ambiguous_sequence"):
        return "SEQUENCE_AMBIGUOUS"
    if report.get("entry_triggered"):
        return "ENTRY_TRIGGERED_TRACKING"
    return "WAITING_FOR_ENTRY"


def is_final_verdict(verdict, t2):
    v = str(verdict or "").strip().upper()
    return (
        v in ("T2 HIT", "SL HIT")
        or v.startswith(("T1 HIT — STOPPED", "AMBIGUOUS",
                         "GAP ENTRY — TARGET ALREADY PASSED", "EXPIRED"))
        or (v == "T1 HIT" and t2 is None)
    )


def valid_record(item):
    def positive_price(v):
        return (not isinstance(v, bool) and isinstance(v, (int, float))
                and math.isfinite(v) and v > 0)

    def optional_percent(v):
        return (not isinstance(v, bool) and isinstance(v, (int, float))
                and math.isfinite(v) and 0 <= v <= 100)

    try:
        if not isinstance(item, dict) or not str(item.get("stock", "")).strip():
            return False
        direction = item.get("direction")
        if direction not in ("LONG", "SHORT"):
            return False
        if not all(positive_price(item.get(k)) for k in ("entry", "sl", "t1")):
            return False
        t2 = item.get("t2")
        if t2 is not None and not positive_price(t2):
            return False
        entry, sl, t1 = item["entry"], item["sl"], item["t1"]
        if direction == "LONG":
            if not sl < entry < t1 or (t2 is not None and not t1 < t2):
                return False
        else:
            if not sl > entry > t1 or (t2 is not None and not t2 < t1):
                return False
        for key in ("original_score", "original_t1_chance", "original_t2_chance",
                    "original_sl_chance"):
            if key in item and item[key] is not None and not optional_percent(item[key]):
                return False
        parse_signal_datetime(item)
        return True
    except Exception:
        return False


def journal_fingerprint(signal, report, policy):
    return "|".join(str(x) for x in (
        policy, signal["entry"], signal["sl"], signal["t1"], signal["t2"], report["verdict"],
        report["entry_trigger_time"], report["t1_hit_time"], report["t2_hit_time"],
        report["sl_hit_time"], report["post_t1_stop_time"]))


POLICIES = ("BREAKEVEN", "ORIGINAL_SL", "NONE")
POLICY_HELP = {
    "BREAKEVEN": "After T1, stop is set to fill price. T2 is tracked.",
    "ORIGINAL_SL": "After T1, original SL remains active.",
    "NONE": "After T1, no stop is tracked.",
}


def realized_r_for(signal, report, policy):
    """Realized R for outcomes whose exit price is determinable; else None.

    Assumes the whole position is held to the final exit (no partial booking at T1).
    """
    verdict = str(report.get("verdict", "")).upper()
    fill = _num(report.get("fill_price")) or _num(signal.get("entry"))
    sl = _num(signal.get("sl"))
    if not fill or sl is None:
        return None
    risk = abs(fill - sl)
    if risk <= 0:
        return None

    def rr(level):
        lv = _num(level)
        return None if lv is None else round(abs(lv - fill) / risk, 3)

    if verdict == "T2 HIT":
        return rr(signal.get("t2"))
    if verdict == "SL HIT":
        return -1.0
    if verdict == "T1 HIT" and signal.get("t2") is None:
        return rr(signal.get("t1"))
    if verdict.startswith("T1 HIT — STOPPED"):
        if policy == "BREAKEVEN":
            return 0.0
        if policy == "ORIGINAL_SL":
            return -1.0
    return None


def _vault_key():
    """Local AES key for the encrypted credential vault (app-private file fallback)."""
    try:
        from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    except Exception as exc:
        raise RuntimeError("Credential vault requires cryptography (AES-GCM).") from exc
    if TOKEN_KEY_FILE.exists():
        key = TOKEN_KEY_FILE.read_bytes()
        if len(key) != 32:
            raise RuntimeError("Credential vault key is damaged. Re-enter credentials after recovery.")
    else:
        key = os.urandom(32)
        fd = os.open(str(TOKEN_KEY_FILE), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
        with os.fdopen(fd, "wb") as f:
            f.write(key); f.flush(); os.fsync(f.fileno())
    try: os.chmod(TOKEN_KEY_FILE, 0o600)
    except Exception: pass
    return AESGCM(key)



def load_credential_vault():
    if not CREDENTIAL_VAULT_FILE.exists():
        return {"firebase_api_key": "", "firebase_project_id": ""}
    raw = CREDENTIAL_VAULT_FILE.read_bytes()
    if not raw.startswith(b"SDCV1") or len(raw) < 34:
        raise RuntimeError("Credential vault format invalid; credentials must be re-entered.")
    try:
        data = _vault_key().decrypt(raw[5:17], raw[17:], b"SignalDoctorProCredentialVaultV1")
        result = json.loads(data.decode("utf-8"))
        return {"firebase_api_key": str(result.get("firebase_api_key", "")), "firebase_project_id": str(result.get("firebase_project_id", ""))}
    except Exception as exc:
        raise RuntimeError("Unable to decrypt credential vault. Re-enter credentials or restore the vault/key pair.") from exc



def save_credential_vault(credentials):
    clean = {"firebase_api_key": str(credentials.get("firebase_api_key", "")), "firebase_project_id": str(credentials.get("firebase_project_id", ""))}
    cipher = _vault_key(); nonce = os.urandom(12)
    payload = cipher.encrypt(nonce, json.dumps(clean).encode("utf-8"), b"SignalDoctorProCredentialVaultV1")
    atomic_write(CREDENTIAL_VAULT_FILE, b"SDCV1" + nonce + payload)
    try: os.chmod(CREDENTIAL_VAULT_FILE, 0o600)
    except Exception: pass


def load_settings():
    cfg = {"post_t1_policy": "BREAKEVEN", "risk_per_trade": 0.0, "holidays": [], "firebase_api_key": "", "firebase_project_id": ""}
    data = {}
    try:
        data = json.loads(SETTINGS_FILE.read_text(encoding="utf-8"))
        if data.get("post_t1_policy") in POLICIES: cfg["post_t1_policy"] = data["post_t1_policy"]
        cfg["risk_per_trade"] = max(0.0, safe_float(data.get("risk_per_trade", 0), 0.0))
        hol = []
        for h in data.get("holidays", []) or []:
            try: datetime.strptime(str(h), "%Y-%m-%d"); hol.append(str(h))
            except ValueError: continue
        cfg["holidays"] = hol
    except Exception: pass
    # One-time migration: move legacy Firebase values from plaintext settings to vault.
    legacy_creds = {"firebase_api_key": str(data.get("firebase_api_key", "")), "firebase_project_id": str(data.get("firebase_project_id", ""))}
    try:
        vault = load_credential_vault()
        if any(legacy_creds.values()) and not any(vault.values()):
            save_credential_vault(legacy_creds); vault = legacy_creds
        cfg.update(vault)
        if any(legacy_creds.values()):
            save_settings(cfg)  # rewrites settings without plaintext credential fields
    except Exception:
        cfg.update({"firebase_api_key": "", "firebase_project_id": ""})
    NSE_HOLIDAYS.clear(); NSE_HOLIDAYS.update(cfg["holidays"])
    return cfg



def save_settings(cfg):
    # Credentials are deliberately excluded from settings.json; only vault ciphertext stores them.
    safe_cfg = {k: v for k, v in cfg.items() if k not in ("firebase_api_key", "firebase_project_id")}
    atomic_write(SETTINGS_FILE, json.dumps(safe_cfg, indent=2))


def export_file(name, data):
    try:
        from jnius import autoclass
    except Exception:
        autoclass = None
    if autoclass is not None:
        PythonActivity = autoclass("org.kivy.android.PythonActivity")
        ContentValues = autoclass("android.content.ContentValues")
        Downloads = autoclass("android.provider.MediaStore$Downloads")
        resolver = PythonActivity.mActivity.getContentResolver()
        values = ContentValues()
        values.put("_display_name", name)
        values.put("mime_type", "text/csv")
        values.put("relative_path", "Download")
        uri = resolver.insert(Downloads.EXTERNAL_CONTENT_URI, values)
        if uri is None:
            raise RuntimeError("Android refused to create the file")
        stream = resolver.openOutputStream(uri)
        try:
            stream.write(bytearray(data))
        finally:
            stream.close()
        return f"Downloads/{name}"
    folder = Path.home() / "Downloads"
    if not folder.exists():
        folder = BASE_DIR / "exports"
    folder.mkdir(parents=True, exist_ok=True)
    target = folder / name
    target.write_bytes(data)
    return str(target)


def friendly_error(exc):
    if isinstance(exc, requests.HTTPError) and exc.response is not None:
        code = exc.response.status_code
        if code in (401, 403):
            return "Upstox token invalid or expired. Update token in MORE."
        if code == 429:
            return "Upstox rate limit hit. Wait a minute."
        return f"Upstox HTTP {code}."
    if isinstance(exc, (requests.ConnectionError, requests.Timeout)):
        return "Network connection issue. Check internet."
    return str(exc)


def parse_iso_timestamp(value):
    text = str(value).strip()
    if text.endswith("Z"):
        text = text[:-1] + "+00:00"
    parsed = datetime.fromisoformat(text)
    if parsed.tzinfo is None:
        parsed = parsed.replace(tzinfo=IST)
    return parsed.astimezone(IST)


def normalize_time(text):
    t = str(text).strip().replace(".", ":").replace(" ", "")
    if not t:
        n = now_ist()
        return f"{n.hour:02d}:{(n.minute // 5) * 5:02d}"
    if ":" not in t:
        if t.isdigit() and len(t) in (3, 4):
            t = t[:-2] + ":" + t[-2:]
        else:
            raise ValueError("Time example: 14:55 or 1455")
    try:
        h, m = t.split(":", 1)
        h, m = int(h), int(m)
    except ValueError:
        raise ValueError("Time example: 14:55 or 1455")
    if not (0 <= h < 24 and 0 <= m < 60):
        raise ValueError("Time out of range")
    return f"{h:02d}:{m:02d}"


def parse_signal_datetime(signal):
    text = f"{signal['signal_date']} {signal['signal_time']}"
    try:
        return datetime.strptime(text, "%Y-%m-%d %H:%M").replace(tzinfo=IST)
    except ValueError as exc:
        raise ValueError("Date YYYY-MM-DD, Time HH:MM") from exc


FIELD_ALIASES = {
    "stock": "stock", "symbol": "stock",
    "direction": "direction", "dir": "direction", "side": "direction",
    "signal date": "signal_date", "date": "signal_date",
    "signal time": "signal_time", "time": "signal_time",
    "entry": "entry",
    "sl": "sl", "stop loss": "sl", "stop-loss": "sl", "stoploss": "sl",
    "t1": "t1", "target1": "t1", "target 1": "t1",
    "t2": "t2", "target2": "t2", "target 2": "t2",
    "original score": "original_score", "score": "original_score",
    "original t1 chance": "original_t1_chance", "t1 chance": "original_t1_chance",
    "original t2 chance": "original_t2_chance", "t2 chance": "original_t2_chance",
    "original sl chance": "original_sl_chance", "sl chance": "original_sl_chance",
    "instrument key": "instrument_key",
}


def build_signal(raw):
    stock = str(raw.get("stock", "")).strip().upper()
    if not stock:
        raise ValueError("Stock is required")

    entry = safe_float(raw.get("entry"))
    sl = safe_float(raw.get("sl"))
    t1 = safe_float(raw.get("t1"))
    t2_text = str(raw.get("t2", "")).strip()
    t2 = safe_float(t2_text) if t2_text else None
    if not all(v > 0 for v in (entry, sl, t1)) or (t2 is not None and t2 <= 0):
        raise ValueError("Prices must be positive numbers")

    direction = str(raw.get("direction", "")).strip().upper()
    direction = {"BUY": "LONG", "SELL": "SHORT"}.get(direction, direction)
    if not direction:
        direction = "LONG" if sl < entry else "SHORT"
    if direction not in ("LONG", "SHORT"):
        raise ValueError("Direction must be LONG or SHORT")

    if direction == "LONG" and not (sl < entry < t1 and (t2 is None or t1 < t2)):
        raise ValueError("LONG geometry: SL < Entry < T1 < T2")
    if direction == "SHORT" and not (sl > entry > t1 and (t2 is None or t1 > t2)):
        raise ValueError("SHORT geometry: SL > Entry > T1 > T2")

    date_text = str(raw.get("signal_date", "")).strip() or now_ist().strftime("%Y-%m-%d")
    # Integrity patch: reject malformed dates before IDs/storage/UI can propagate them.
    try:
        parsed_date = datetime.strptime(date_text, "%Y-%m-%d")
        if parsed_date.strftime("%Y-%m-%d") != date_text:
            raise ValueError
    except Exception:
        raise ValueError("Signal date must be valid YYYY-MM-DD (example: 2026-11-26)")
    time_text = normalize_time(raw.get("signal_time", ""))
    try:
        datetime.strptime(time_text, "%H:%M")
    except Exception:
        raise ValueError("Signal time must be valid HH:MM (24-hour format)")
    immutable_key = "|".join(str(x) for x in (stock, direction, date_text, time_text,
                                                   entry, sl, t1, t2))
    stable_signal_id = hashlib.sha256(immutable_key.encode("utf-8")).hexdigest()[:32]
    signal = {
        "id": stable_signal_id,
        "stock": stock,
        "direction": direction,
        "signal_date": date_text,
        "signal_time": time_text,
        "entry": entry, "sl": sl, "t1": t1, "t2": t2,
        "original_score": safe_float(raw.get("original_score", 0)),
        "original_t1_chance": safe_float(raw.get("original_t1_chance", 55)),
        "original_t2_chance": safe_float(raw.get("original_t2_chance", 35)),
        "original_sl_chance": safe_float(raw.get("original_sl_chance", 25)),
        "instrument_key": str(raw.get("instrument_key", "")).strip(),
        "created_at": now_text(),
        "signal_id": stable_signal_id,
        "status": "ACTIVE", "last_verdict": "NOT VALIDATED",
        "validation_state": "NOT_VALIDATED", "tracking_state": "NOT_STARTED",
        "session_state": "IN_SESSION", "audit_state": "NOT_DUE",
        "final_outcome": "", "is_finalized": False, "finalized_at": "",
        "lifecycle_version": LIFECYCLE_VERSION, "lifecycle_events": [],
        "last_cmp": 0.0, "max_price_seen": 0.0, "min_price_seen": 0.0,
        "mfe": 0.0, "mae": 0.0,
    }
    parse_signal_datetime(signal)
    return signal


def parse_signal_text(text):
    raw = {}
    for line in text.splitlines():
        if ":" not in line:
            continue
        left, right = line.split(":", 1)
        key = FIELD_ALIASES.get(left.strip().lower())
        if key:
            raw[key] = right.strip()
    if not raw.get("stock"):
        raise ValueError("Clipboard has no 'Stock: SYMBOL' line")
    return build_signal(raw)


# ------------------------------------------------------------
# Local backend repository (Firebase-independent; cloud adapter can be added later)
# ------------------------------------------------------------

def backend_init():
    """Create the local durable backend schema. Uses one short-lived connection per call."""
    BACKEND_DB_FILE.parent.mkdir(parents=True, exist_ok=True)
    with sqlite3.connect(str(BACKEND_DB_FILE), timeout=15) as db:
        db.execute("PRAGMA journal_mode=WAL")
        db.execute("PRAGMA foreign_keys=ON")
        db.executescript("""
        CREATE TABLE IF NOT EXISTS backend_meta (
            key TEXT PRIMARY KEY, value TEXT NOT NULL
        );
        CREATE TABLE IF NOT EXISTS signal_records (
            signal_id TEXT PRIMARY KEY, symbol TEXT NOT NULL, signal_date TEXT,
            signal_time TEXT, direction TEXT, lifecycle_state TEXT,
            payload_json TEXT NOT NULL, updated_at TEXT NOT NULL
        );
        CREATE TABLE IF NOT EXISTS journal_events (
            event_id TEXT PRIMARY KEY, signal_id TEXT NOT NULL,
            checked_at TEXT NOT NULL, status TEXT, verdict TEXT,
            payload_json TEXT NOT NULL
        );
        CREATE INDEX IF NOT EXISTS idx_journal_signal_time
            ON journal_events(signal_id, checked_at);
        CREATE TABLE IF NOT EXISTS audited_outcomes (
            signal_id TEXT PRIMARY KEY, outcome_label TEXT NOT NULL,
            realized_r REAL, audited_at TEXT NOT NULL, payload_json TEXT NOT NULL
        );
        CREATE TABLE IF NOT EXISTS backend_errors (
            id INTEGER PRIMARY KEY AUTOINCREMENT, created_at TEXT NOT NULL,
            component TEXT NOT NULL, message TEXT NOT NULL
        );
        """)
        db.execute("INSERT OR REPLACE INTO backend_meta(key,value) VALUES(?,?)",
                   ("schema_version", str(BACKEND_SCHEMA_VERSION)))
        db.commit()
    return str(BACKEND_DB_FILE)


def backend_record_error(component, message):
    try:
        backend_init()
        with sqlite3.connect(str(BACKEND_DB_FILE), timeout=10) as db:
            db.execute("INSERT INTO backend_errors(created_at,component,message) VALUES(?,?,?)",
                       (now_text(), str(component)[:100], str(message)[:1000]))
            db.commit()
    except Exception:
        pass


def backend_upsert_signals(signals):
    try:
        backend_init()
        with sqlite3.connect(str(BACKEND_DB_FILE), timeout=15) as db:
            for signal in signals or []:
                if not isinstance(signal, dict):
                    continue
                sid = str(signal.get("signal_id") or signal.get("id") or "").strip()
                if not sid:
                    continue
                db.execute("""INSERT INTO signal_records
                    (signal_id,symbol,signal_date,signal_time,direction,lifecycle_state,payload_json,updated_at)
                    VALUES(?,?,?,?,?,?,?,?) ON CONFLICT(signal_id) DO UPDATE SET
                    symbol=excluded.symbol,signal_date=excluded.signal_date,signal_time=excluded.signal_time,
                    direction=excluded.direction,lifecycle_state=excluded.lifecycle_state,
                    payload_json=excluded.payload_json,updated_at=excluded.updated_at""",
                    (sid,str(signal.get("stock") or ""),str(signal.get("signal_date") or ""),
                     str(signal.get("signal_time") or ""),str(signal.get("direction") or ""),
                     str(signal.get("audit_state") or signal.get("tracking_state") or ""),
                     json.dumps(signal,ensure_ascii=False,default=str),now_text()))
            db.commit()
    except Exception as exc:
        backend_record_error("SIGNAL_UPSERT", exc)


def backend_append_journal(row):
    try:
        backend_init()
        with sqlite3.connect(str(BACKEND_DB_FILE), timeout=15) as db:
            db.execute("INSERT OR IGNORE INTO journal_events(event_id,signal_id,checked_at,status,verdict,payload_json) VALUES(?,?,?,?,?,?)",
                (str(row.get("event_id") or ""),str(row.get("signal_id") or ""),
                 str(row.get("checked_at") or now_text()),str(row.get("status") or ""),
                 str(row.get("verdict") or ""),json.dumps(row,ensure_ascii=False,default=str)))
            db.commit()
    except Exception as exc:
        backend_record_error("JOURNAL_APPEND", exc)


def backend_upsert_audited_outcome(signal_id, label, realized_r, payload):
    try:
        backend_init()
        with sqlite3.connect(str(BACKEND_DB_FILE), timeout=15) as db:
            db.execute("""INSERT INTO audited_outcomes(signal_id,outcome_label,realized_r,audited_at,payload_json)
                VALUES(?,?,?,?,?) ON CONFLICT(signal_id) DO UPDATE SET
                outcome_label=excluded.outcome_label,realized_r=excluded.realized_r,
                audited_at=excluded.audited_at,payload_json=excluded.payload_json""",
                (str(signal_id),str(label),_num(realized_r),now_text(),json.dumps(payload,ensure_ascii=False,default=str)))
            db.commit()
    except Exception as exc:
        backend_record_error("AUDITED_OUTCOME", exc)


def backend_health():
    """Return counts and local database integrity without requiring network access."""
    try:
        backend_init()
        with sqlite3.connect(str(BACKEND_DB_FILE), timeout=10) as db:
            integrity=db.execute("PRAGMA integrity_check").fetchone()[0]
            counts={name:db.execute("SELECT COUNT(*) FROM "+name).fetchone()[0]
                    for name in ("signal_records","journal_events","audited_outcomes","backend_errors")}
        return {"ok":integrity=="ok","integrity":integrity,"counts":counts,"database":str(BACKEND_DB_FILE)}
    except Exception as exc:
        return {"ok":False,"integrity":"ERROR","reason":str(exc)}


# ------------------------------------------------------------
# Storage
# ------------------------------------------------------------

class Storage:
    warning = ""

    @staticmethod
    def _read_list(path):
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except Exception:
            return None
        return data if isinstance(data, list) else None

    @staticmethod
    def load_signals():
        loaded = Storage._read_list(SIGNALS_FILE) if SIGNALS_FILE.exists() else None
        if loaded is None and SIGNALS_FILE.exists():
            try:
                SIGNALS_FILE.replace(SIGNALS_FILE.with_name(
                    SIGNALS_FILE.name + ".corrupt-" + now_ist().strftime("%Y%m%d%H%M%S")))
            except Exception:
                pass
            loaded = Storage._read_list(SIGNALS_BACKUP)
            Storage.warning = "Recovered signals from backup."
        elif loaded is None:
            loaded = Storage._read_list(SIGNALS_BACKUP)
        if loaded is None:
            return []
        today = now_ist().strftime("%Y-%m-%d")
        out, skipped = [], 0
        for item in loaded:
            if not isinstance(item, dict):
                continue
            # Never migrate a missing legacy date as TODAY: that could revive a stale trade.
            for k, v in (("signal_date", "1970-01-01"), ("signal_time", "09:15"),
                         ("status", "ACTIVE"), ("last_verdict", "NOT VALIDATED"),
                         ("last_cmp", 0.0), ("max_price_seen", 0.0),
                         ("min_price_seen", 0.0), ("mfe", 0.0), ("mae", 0.0),
                         ("instrument_key", "")):
                item.setdefault(k, v)
            item.setdefault("id", "|".join(str(item.get(k, "")) for k in (
                "stock", "direction", "signal_date", "signal_time")))
            if not item.get("signal_id"):
                seed = "|".join(str(item.get(k, "")) for k in (
                    "stock", "direction", "signal_date", "signal_time", "entry", "sl", "t1", "t2"))
                item["signal_id"] = hashlib.sha256(seed.encode("utf-8")).hexdigest()[:24]
            lifecycle_defaults(item)
            if not valid_record(item):
                skipped += 1
                continue
            # Legacy terminal-looking verdicts are not treated as audited final outcomes.
            # They remain evidence snapshots until a future EOD audit explicitly finalizes them.
            if item.get("signal_date") != today and not lifecycle_finalized(item):
                item["session_state"] = "CLOSED"
                item["tracking_state"] = "STOPPED_SESSION_END"
                item["audit_state"] = "AUDIT_PENDING"
                item["status"] = "AUDIT_PENDING"
                item.setdefault("audit_pending_at", now_text())
            out.append(item)
        if skipped:
            Storage.warning = (Storage.warning + " " if Storage.warning else "") + \
                f"Skipped {skipped} invalid saved signal(s)."
        return out

    @staticmethod
    def save_signals(signals):
        with _STORAGE_LOCK:
            Storage._save_signals_unlocked(signals)

    @staticmethod
    def _save_signals_unlocked(signals):
        if SIGNALS_FILE.exists() and Storage._read_list(SIGNALS_FILE) is not None:
            try:
                shutil.copy2(SIGNALS_FILE, SIGNALS_BACKUP)
            except Exception:
                pass
        atomic_write(SIGNALS_FILE, json.dumps(signals, indent=2, ensure_ascii=False))
        backend_upsert_signals(signals)

    @staticmethod
    def _token_cipher():
        """AES-GCM token encryption.

        NOTE: the key file sits in the same app-private directory as the ciphertext,
        so this protects against casual file copying/backup leaks, not against a
        rooted device or app-sandbox compromise. Android Keystore (via jnius) would
        be the stronger option.
        """
        try:
            from cryptography.hazmat.primitives.ciphers.aead import AESGCM
        except Exception as exc:
            raise RuntimeError("Secure token storage requires the 'cryptography' package. Install it in Pydroid 3.") from exc
        key_path = USER_TOKEN_KEY_FILE
        if USER_DATA_DIR is None:
            raise RuntimeError("Sign in before accessing the account's Upstox token vault.")
        if key_path.exists():
            key = key_path.read_bytes()
            if len(key) != 32:
                raise RuntimeError("This account's token encryption key is damaged; re-enter the token.")
        else:
            key = os.urandom(32)
            fd = os.open(str(key_path), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            with os.fdopen(fd, "wb") as handle:
                handle.write(key)
                handle.flush()
                os.fsync(handle.fileno())
        try:
            os.chmod(key_path, 0o600)
        except Exception:
            pass
        return AESGCM(key)

    @staticmethod
    def save_token(token):
        value = str(token or "").strip()
        if not value:
            raise ValueError("Token is empty")
        cipher = Storage._token_cipher()
        nonce = os.urandom(12)
        encrypted = cipher.encrypt(nonce, value.encode("utf-8"), b"SignalDoctorProTokenV1")
        atomic_write(TOKEN_FILE, b"SDPT1" + nonce + encrypted)
        try:
            os.chmod(TOKEN_FILE, 0o600)
        except Exception:
            pass

    @staticmethod
    def load_token():
        if not TOKEN_FILE.exists():
            # One-time migration from plaintext token file to encrypted storage.
            if LEGACY_TOKEN_FILE.exists():
                legacy_value = LEGACY_TOKEN_FILE.read_text(encoding="utf-8").strip()
                if legacy_value:
                    Storage.save_token(legacy_value)
                try:
                    LEGACY_TOKEN_FILE.unlink()
                except Exception:
                    pass
                return legacy_value
            return ""
        payload = TOKEN_FILE.read_bytes()
        if not payload.startswith(b"SDPT1") or len(payload) < 34:
            raise RuntimeError("Saved token is not in the encrypted V1 format. Re-enter and save your token.")
        cipher = Storage._token_cipher()
        try:
            return cipher.decrypt(payload[5:17], payload[17:], b"SignalDoctorProTokenV1").decode("utf-8").strip()
        except Exception as exc:
            raise RuntimeError("Cannot decrypt saved token. Re-enter and save it; the key may have changed.") from exc

    JOURNAL_FIELDS = [
        "schema_version", "event_id", "signal_id", "checked_at", "market_state",
        "stock", "direction", "signal_date", "signal_time", "entry", "fill_price",
        "cmp", "ltp_available", "last_candle_time", "sl", "t1", "t2",
        "entry_triggered", "entry_trigger_time", "t1_hit", "t1_hit_time",
        "t2_hit", "t2_hit_time", "sl_hit", "sl_hit_time", "ambiguous_sequence",
        "mfe", "mae", "max_price_seen", "min_price_seen", "verdict", "status",
        "live_score", "live_t1_chance", "live_t2_chance", "live_sl_risk", "reason",
        "post_t1_policy", "realized_r"
    ]

    @staticmethod
    def append_journal(signal, r):
        """Append one schema-stable event; rotate incompatible legacy CSVs safely."""
        fields = Storage.JOURNAL_FIELDS
        signal_id = str(signal.get("signal_id") or signal.get("id") or "")
        checked = now_text()
        policy = r.get("post_t1_policy", "")
        realized = realized_r_for(signal, r, policy)
        event_payload = "|".join(str(x) for x in (
            signal_id, r.get("last_candle_time"), r.get("verdict"), r.get("status"),
            r.get("entry_trigger_time"), r.get("t1_hit_time"), r.get("t2_hit_time"),
            r.get("sl_hit_time"), r.get("fill_price"), r.get("ambiguous_sequence"), policy))
        event_id = hashlib.sha256(event_payload.encode("utf-8")).hexdigest()[:24]
        row = {
            "schema_version": "3", "event_id": event_id, "signal_id": signal_id,
            "checked_at": checked, "market_state": r.get("market_state", ""),
            "stock": signal.get("stock", ""), "direction": signal.get("direction", ""),
            "signal_date": signal.get("signal_date", ""), "signal_time": signal.get("signal_time", ""),
            "entry": signal.get("entry", ""), "fill_price": r.get("fill_price", ""),
            "cmp": r.get("cmp", ""), "ltp_available": bool(r.get("ltp_available", False)),
            "last_candle_time": r.get("last_candle_time", ""),
            "sl": signal.get("sl", ""), "t1": signal.get("t1", ""), "t2": signal.get("t2", ""),
            "entry_triggered": r.get("entry_triggered", False),
            "entry_trigger_time": r.get("entry_trigger_time", ""),
            "t1_hit": r.get("t1_hit", False), "t1_hit_time": r.get("t1_hit_time", ""),
            "t2_hit": r.get("t2_hit", False), "t2_hit_time": r.get("t2_hit_time", ""),
            "sl_hit": r.get("sl_hit", False), "sl_hit_time": r.get("sl_hit_time", ""),
            "ambiguous_sequence": r.get("ambiguous_sequence", False),
            "mfe": r.get("mfe", 0), "mae": r.get("mae", 0),
            "max_price_seen": r.get("max_price_seen", 0), "min_price_seen": r.get("min_price_seen", 0),
            "verdict": r.get("verdict", ""), "status": r.get("status", ""),
            "live_score": r.get("live_score", 0), "live_t1_chance": r.get("live_t1_chance", 0),
            "live_t2_chance": r.get("live_t2_chance", 0), "live_sl_risk": r.get("live_sl_risk", 0),
            "reason": " | ".join(r.get("reasons", [])),
            "post_t1_policy": policy,
            "realized_r": "" if realized is None else realized,
        }
        with _STORAGE_LOCK:
            if JOURNAL_FILE.exists():
                with JOURNAL_FILE.open("r", newline="", encoding="utf-8-sig") as src:
                    reader = csv.reader(src)
                    old_header = next(reader, [])
                    if old_header == fields:
                        for old in reader:
                            if len(old) >= 2 and old[1] == event_id:
                                return False
                        needs_rotate = False
                    else:
                        needs_rotate = bool(old_header)
                if needs_rotate:
                    stamp = now_ist().strftime("%Y%m%d-%H%M%S")
                    legacy = JOURNAL_FILE.with_name(
                        JOURNAL_FILE.stem + ".legacy-" + stamp + JOURNAL_FILE.suffix)
                    suffix = 1
                    while legacy.exists():
                        legacy = JOURNAL_FILE.with_name(
                            JOURNAL_FILE.stem + f".legacy-{stamp}-{suffix}" + JOURNAL_FILE.suffix)
                        suffix += 1
                    JOURNAL_FILE.replace(legacy)
            with JOURNAL_FILE.open("a", newline="", encoding="utf-8") as h:
                writer = csv.DictWriter(h, fieldnames=fields, extrasaction="ignore")
                if h.tell() == 0:
                    writer.writeheader()
                writer.writerow(row)
        backend_append_journal(row)
        return True


def write_crash_log(context, exc):
    try:
        with _STORAGE_LOCK:
            if CRASH_LOG_FILE.exists() and CRASH_LOG_FILE.stat().st_size > CRASH_LOG_MAX_BYTES:
                old = CRASH_LOG_FILE.with_name(CRASH_LOG_FILE.name + ".old")
                os.replace(CRASH_LOG_FILE, old)
            with CRASH_LOG_FILE.open("a", encoding="utf-8") as h:
                h.write("\n" + "=" * 70 + "\n" + now_text() + " | " + str(context) + "\n")
                h.write("".join(traceback.format_exception(type(exc), exc, exc.__traceback__)))
    except Exception:
        pass


class _CrashHandler(ExceptionHandler):
    def handle_exception(self, inst):
        write_crash_log("UNEXPECTED KIVY UI EXCEPTION", inst)
        return ExceptionManager.PASS


ExceptionManager.add_handler(_CrashHandler())


# ------------------------------------------------------------
# Upstox client
# ------------------------------------------------------------

class UpstoxClient:
    _symbol_map = None
    _instrument_meta = {}
    _map_time = 0.0
    _hourly_cache = {}
    _hourly_cache_time = {}
    _load_lock = threading.Lock()

    def __init__(self, token=""):
        self.token = token.strip()

    def headers(self):
        h = {"Accept": "application/json", "Content-Type": "application/json"}
        if self.token:
            h["Authorization"] = f"Bearer {self.token}"
        return h

    def _download_instruments(self):
        r = http_get(NSE_INSTRUMENTS_URL, timeout=REQUEST_TIMEOUT)
        try:
            items = json.loads(gzip.decompress(r.content).decode("utf-8"))
        except Exception as exc:
            raise ValueError("Invalid instrument file format") from exc
        if not isinstance(items, list):
            raise ValueError("Invalid instrument file format")
        tmp = INSTRUMENTS_FILE.with_name(INSTRUMENTS_FILE.name + ".tmp")
        tmp.write_bytes(r.content)
        os.replace(tmp, INSTRUMENTS_FILE)

    @staticmethod
    def _instrument_file_ok():
        return INSTRUMENTS_FILE.exists() and INSTRUMENTS_FILE.stat().st_size > 1000

    @staticmethod
    def _instrument_file_stale():
        try:
            return _time.time() - INSTRUMENTS_FILE.stat().st_mtime > 86400
        except OSError:
            return True

    def _load_map(self):
        if UpstoxClient._symbol_map is not None and _time.time() - UpstoxClient._map_time < 86400:
            return UpstoxClient._symbol_map
        with UpstoxClient._load_lock:
            # Re-check: another thread may have finished loading while we waited.
            if UpstoxClient._symbol_map is not None and _time.time() - UpstoxClient._map_time < 86400:
                return UpstoxClient._symbol_map
            # V3.1: refresh the on-disk file daily; fall back to the old copy if offline.
            if not self._instrument_file_ok():
                self._download_instruments()
            elif self._instrument_file_stale():
                try:
                    self._download_instruments()
                except Exception as exc:
                    write_crash_log("INSTRUMENT REFRESH (using cached file)", exc)
            try:
                with gzip.open(INSTRUMENTS_FILE, "rt", encoding="utf-8") as h:
                    items = json.load(h)
            except Exception:
                self._download_instruments()
                with gzip.open(INSTRUMENTS_FILE, "rt", encoding="utf-8") as h:
                    items = json.load(h)
            equity_rows = [i for i in items if isinstance(i, dict)
                           and str(i.get("segment", "")).upper() == "NSE_EQ"
                           and str(i.get("instrument_type", "")).upper() == "EQ"
                           and i.get("instrument_key") and i.get("trading_symbol")]
            UpstoxClient._symbol_map = {
                str(i.get("trading_symbol", "")).upper(): i["instrument_key"]
                for i in equity_rows
            }
            UpstoxClient._instrument_meta = {
                str(i.get("trading_symbol", "")).upper(): {
                    "instrument_key": i.get("instrument_key", ""),
                    "tick_size": (safe_float(i.get("tick_size", 0), 0) / 100.0 if str(i.get("segment", "")).upper() == "NSE_EQ" and safe_float(i.get("tick_size", 0), 0) >= 1 else safe_float(i.get("tick_size", 0), 0)),
                    "lot_size": safe_float(i.get("lot_size", 0), 0),
                    "name": str(i.get("name", "")),
                } for i in equity_rows
            }
            UpstoxClient._map_time = _time.time()
            return UpstoxClient._symbol_map

    def resolve_instrument_details(self, symbol):
        self._load_map()
        details = dict(UpstoxClient._instrument_meta.get(symbol.upper().strip(), {}))
        if not details:
            raise ValueError(f"NSE instrument details not found for {symbol}")
        return details

    def fetch_1min_candles(self, instrument_key):
        """Fetch current-session 1-minute OHLCV master feed from Upstox V3."""
        url = INTRADAY_1M_URL.format(instrument_key=quote(instrument_key, safe=""))
        started = _time.time()
        r = http_get(url, headers=self.headers(), timeout=REQUEST_TIMEOUT)
        r.raise_for_status()
        raw = r.json().get("data", {}).get("candles", [])
        candles, latest_ok, seen = [], now_ist() + timedelta(minutes=2), set()
        for row in raw:
            try:
                if len(row) < 6: continue
                dt = parse_iso_timestamp(row[0])
                o, h, lo, cl, vol = (float(row[i]) for i in range(1, 6))
                if (not all(math.isfinite(x) for x in (o,h,lo,cl,vol)) or min(o,h,lo,cl)<=0 or vol<0
                        or h<max(o,cl,lo) or lo>min(o,cl) or dt>latest_ok or dt in seen):
                    continue
                seen.add(dt)
                candles.append({"timestamp":row[0],"dt":dt,"open":o,"high":h,"low":lo,"close":cl,"volume":vol})
            except Exception: continue
        candles.sort(key=lambda c:c["dt"])
        if not candles: raise ValueError("No valid intraday 1-minute candles received")
        self.last_1m_fetch_seconds = round(_time.time()-started,2)
        return candles


    def fetch_5min_candles(self, instrument_key):
        """Compatibility method: 1m master feed aggregated into complete 5m bars."""
        self.last_1m_candles = self.fetch_1min_candles(instrument_key)
        candles = aggregate_1m_candles(self.last_1m_candles, 5)
        if not candles: raise ValueError("1-minute feed received, but no complete 5-minute candles could be aggregated")
        return candles

    def fetch_historical_1min_candles(self, instrument_key, trading_date):
        """Fetch date-specific historical 1-minute bars for user-entered past sessions."""
        day = datetime.strptime(str(trading_date), "%Y-%m-%d").date()
        url = HISTORICAL_1M_URL.format(instrument_key=quote(instrument_key, safe=""),
                                      to_date=day.isoformat(), from_date=day.isoformat())
        r = http_get(url, retries=2, headers=self.headers(), timeout=REQUEST_TIMEOUT)
        r.raise_for_status()
        raw = r.json().get("data", {}).get("candles", [])
        rows, seen = [], set()
        for row in raw:
            try:
                if len(row) < 6: continue
                dt = parse_iso_timestamp(row[0])
                o,h,lo,cl,vol = (float(row[i]) for i in range(1,6))
                if (dt.date()!=day or dt in seen or not all(math.isfinite(v) for v in (o,h,lo,cl,vol))
                    or min(o,h,lo,cl)<=0 or vol<0 or h<max(o,cl,lo) or lo>min(o,cl)): continue
                seen.add(dt)
                rows.append({"timestamp":row[0],"dt":dt,"open":o,"high":h,"low":lo,"close":cl,"volume":vol})
            except Exception: continue
        rows.sort(key=lambda x:x["dt"])
        if not rows: raise ValueError("No historical 1-minute candles returned for %s. Check date, trading day, and Upstox API access." % day.isoformat())
        self.last_1m_candles = rows
        candles = aggregate_1m_candles(rows, 5)
        if not candles: raise ValueError("Historical data received, but no completed 5-minute bars could be aggregated.")
        return candles

    def fetch_hourly_candles(self, instrument_key, lookback_days=45):
        """Fetch historical 1-hour candles for multi-day trend context (Upstox V3)."""
        cached = UpstoxClient._hourly_cache.get(instrument_key)
        cached_at = UpstoxClient._hourly_cache_time.get(instrument_key, 0.0)
        if cached is not None and _time.time() - cached_at < 900:
            return list(cached)
        end_date = now_ist().date()
        start_date = end_date - timedelta(days=max(10, min(int(lookback_days), 90)))
        url = HISTORICAL_HOURLY_URL.format(
            instrument_key=quote(instrument_key, safe=""),
            to_date=end_date.isoformat(), from_date=start_date.isoformat())
        response = http_get(url, retries=2, headers=self.headers(), timeout=12)
        data = response.json().get("data", {}).get("candles", [])
        rows, seen = [], set()
        for row in data:
            try:
                if len(row) < 6: continue
                dt = parse_iso_timestamp(row[0])
                o, h, lo, cl, vol = (_num(row[i]) for i in range(1, 6))
                if any(v is None for v in (o, h, lo, cl, vol)): continue
                if min(o, h, lo, cl) <= 0 or vol < 0 or h < max(o, cl, lo) or lo > min(o, cl): continue
                if dt in seen: continue
                seen.add(dt)
                rows.append({"timestamp": row[0], "dt": dt, "open": o, "high": h,
                            "low": lo, "close": cl, "volume": vol})
            except Exception: continue
        rows.sort(key=lambda c: c["dt"])
        UpstoxClient._hourly_cache[instrument_key] = list(rows)
        UpstoxClient._hourly_cache_time[instrument_key] = _time.time()
        return rows

    def fetch_ltp(self, instrument_key):
        if not self.token:
            return None
        r = http_get(LTP_URL, retries=2, params={"instrument_key": instrument_key},
                     headers=self.headers(), timeout=REQUEST_TIMEOUT)
        r.raise_for_status()
        data = r.json().get("data", {})
        if not data:
            return None
        first = next(iter(data.values()))
        for k in ("last_price", "ltp", "last_traded_price"):
            if k in first:
                v = safe_float(first[k], 0.0)
                return v if v > 0 else None
        return None


# ------------------------------------------------------------
# Validation engine
# ------------------------------------------------------------

class CandleValidator:
    def __init__(self, policy="BREAKEVEN"):
        self.policy = policy if policy in POLICIES else "BREAKEVEN"

    def validate(self, signal, all_candles, ltp=None):
        if not isinstance(signal, dict) or signal.get("direction") not in ("LONG", "SHORT"):
            raise ValueError("Signal must be a valid LONG or SHORT record")
        try:
            entry, sl, t1 = (_num(signal.get(k)) for k in ("entry", "sl", "t1"))
            t2_raw = signal.get("t2")
            t2 = _num(t2_raw) if t2_raw is not None else None
            if t2_raw is not None and t2 is None:
                raise ValueError("Invalid T2 price")
            if None in (entry, sl, t1) or min(entry, sl, t1) <= 0:
                raise ValueError("Signal price levels are invalid")
            if signal["direction"] == "LONG" and not (sl < entry < t1 and (t2 is None or t1 < t2)):
                raise ValueError("Invalid LONG price geometry")
            if signal["direction"] == "SHORT" and not (sl > entry > t1 and (t2 is None or t1 > t2)):
                raise ValueError("Invalid SHORT price geometry")
        except TypeError as exc:
            raise ValueError("Signal price levels are invalid") from exc
        valid_candles = []
        for c in all_candles or []:
            try:
                dt = c.get("dt")
                if not isinstance(dt, datetime): continue
                dt = dt.replace(tzinfo=IST) if dt.tzinfo is None else dt.astimezone(IST)
                o, h, lo, cl, vol = (_num(c.get(k)) for k in ("open", "high", "low", "close", "volume"))
                if any(v is None for v in (o, h, lo, cl, vol)): continue
                if min(o, h, lo, cl) <= 0 or vol < 0 or h < max(o, cl, lo) or lo > min(o, cl): continue
                valid_candles.append(dict(c, dt=dt, open=o, high=h, low=lo, close=cl, volume=vol))
            except Exception:
                continue
        valid_candles.sort(key=lambda c: c["dt"])
        if valid_candles:
            dedup = {}
            for candle in valid_candles: dedup[candle["dt"]] = candle
            valid_candles = [dedup[dt] for dt in sorted(dedup)]
        if not valid_candles:
            raise ValueError("No valid candles available for validation")
        # Upstox timestamps are candle START times. A 5-minute candle is eligible
        # for outcome/terminal decisions only after its full interval has elapsed.
        now_ref = now_ist()
        completed_candles = [c for c in valid_candles
                             if c["dt"] + timedelta(minutes=5) <= now_ref]
        if not completed_candles:
            raise ValueError("No completed 5-minute candles yet; forming candles cannot trigger outcomes")
        all_candles = completed_candles
        ltp = _num(ltp)
        if ltp is None or ltp <= 0: ltp = None
        signal_dt = parse_signal_datetime(signal)
        last_day = all_candles[-1]["dt"].date()
        if signal_dt.date() != last_day:
            raise ValueError(
                f"Upstox intraday data covers latest session ({last_day}). "
                f"Signal Date {signal_dt.date()} does not match."
            )
        eligible = [c for c in all_candles if c["dt"] >= signal_dt]
        if not eligible:
            raise ValueError("No candles at or after Signal Time.")
        if signal["direction"] == "LONG":
            return self._validate_long(signal, eligible, all_candles, ltp, short=False)
        return self._validate_short(signal, eligible, all_candles, ltp)

    @staticmethod
    def _blank(cmp_value, last_dt):
        return {
            "cmp": round(cmp_value, 2), "market_state": market_state(last_dt),
            "entry_triggered": False, "entry_trigger_time": "",
            "t1_hit": False, "t1_hit_time": "", "t2_hit": False, "t2_hit_time": "",
            "sl_hit": False, "sl_hit_time": "", "ambiguous_sequence": False,
            "post_t1_stop_hit": False, "post_t1_stop_time": "",
            "fill_price": 0.0, "mfe": 0.0, "mae": 0.0,
            "excursion_uncertain": False,
            "max_price_seen": 0.0, "min_price_seen": 0.0,
            "immediate_support": 0.0, "immediate_resistance": 0.0,
            "warning_level": 0.0, "structure_exit": 0.0, "volume_ratio": 1.0,
            "live_score": 0.0, "live_t1_chance": 0.0, "live_t2_chance": 0.0,
            "live_sl_risk": 0.0, "verdict": "", "status": "", "reasons": [],
        }

    @staticmethod
    def _structure(eligible):
        recent = eligible[-8:]
        latest = eligible[-1]
        previous = eligible[-2] if len(eligible) >= 2 else latest
        vols = [c["volume"] for c in eligible[-12:]]
        prev_vols = vols[:-1]
        avg = sum(prev_vols) / len(prev_vols) if prev_vols else max(1.0, latest["volume"])
        return recent, latest, previous, (latest["volume"] / avg if avg else 1.0)

    def _add_structure(self, r, eligible):
        recent, latest, previous, vr = self._structure(eligible)
        r["immediate_support"] = round(min(c["low"] for c in recent[-4:]), 2)
        r["immediate_resistance"] = round(max(c["high"] for c in recent[-4:]), 2)
        r["warning_level"] = round(min(c["low"] for c in recent[-3:]), 2)
        r["structure_exit"] = round(min(previous["low"], min(c["low"] for c in recent[-4:])), 2)
        r["volume_ratio"] = round(vr, 2)
        return r

    def _validate_long(self, signal, eligible, all_candles, ltp, short):
        # NOTE: SHORT trades arrive here price-inverted (see _validate_short), so every
        # "long" comparison below (is_green, highs, lows) is correct for both sides.
        last = all_candles[-1]
        cmp_value = ltp if ltp is not None else last["close"]
        r = self._blank(cmp_value, last["dt"])
        entry, sl, t1, t2 = signal["entry"], signal["sl"], signal["t1"], signal["t2"]

        fill = entry
        highs, lows = [], []
        terminal = None
        amb_note = ""

        for c in eligible:
            first = not r["entry_triggered"]
            unordered = False
            entry_gap = False
            if first:
                if c["high"] < entry:
                    if c["low"] <= sl:
                        terminal = "INVALIDATED"
                        amb_note = "Original stop level was breached before entry trigger; setup is invalidated."
                        break
                    continue
                r["entry_triggered"] = True
                r["entry_trigger_time"] = c["timestamp"]
                gap = c["open"] >= entry
                fill = c["open"] if gap else entry
                r["fill_price"] = fill
                entry_gap = gap
                unordered = not gap
                if unordered:
                    r["excursion_uncertain"] = True
                if gap and c is eligible[0]:
                    r["reasons"].append(
                        "Entry filled at candle open: price was already beyond entry at signal time. "
                        "Valid for a stop-entry order only; not representative of a limit-pullback entry.")
                if entry_gap and fill >= t1:
                    break

            highs.append(c["high"])
            lows.append(c["low"])

            t1_before = r["t1_hit"]
            hit_t1 = c["high"] >= t1
            hit_t2 = t2 is not None and c["high"] >= t2
            hit_sl = (not t1_before) and c["low"] <= sl
            level = (fill if self.policy == "BREAKEVEN"
                     else sl if self.policy == "ORIGINAL_SL" else None)
            post_stop = bool(t1_before and t2 is not None and level is not None
                             and c["low"] <= level)
            if level is None:
                dipped = False
            elif first and entry_gap:
                dipped = c["low"] < level
            else:
                dipped = c["low"] <= level
            t1_stop_unclear = bool(hit_t1 and not t1_before and t2 is not None
                                   and level is not None and not hit_sl and dipped)
            entry_target_unclear = bool(unordered and (hit_t1 or hit_t2))
            entry_stop_unclear = bool(unordered and hit_sl)
            if entry_stop_unclear:
                r["ambiguous_sequence"] = True
                terminal = "ENTRY_UNCLEAR"
                amb_note = "Entry and stop-loss touched in the same candle; trade sequence is unknown."
                break
            if entry_target_unclear:
                r["ambiguous_sequence"] = True
                terminal = "ENTRY_UNCLEAR"
                amb_note = "Entry and target touched in the same candle."
                break
            if t1_stop_unclear:
                r["ambiguous_sequence"] = True
                terminal = "AMBIGUOUS"
                amb_note = "T1 and the post-T1 stop level touched in the same candle; sequence is unknown."
                break
            if t1_before and hit_t2 and post_stop:
                r["ambiguous_sequence"] = True
                terminal = "AMBIGUOUS"
                amb_note = "T2 and the post-T1 stop touched in the same candle; sequence is unknown."
                break

            if hit_t1 and not r["t1_hit"]:
                r["t1_hit"], r["t1_hit_time"] = True, c["timestamp"]
            if hit_t2 and not r["t2_hit"]:
                r["t2_hit"], r["t2_hit_time"] = True, c["timestamp"]
            if hit_sl and not r["sl_hit"]:
                r["sl_hit"], r["sl_hit_time"] = True, c["timestamp"]

            if hit_sl and (hit_t1 or hit_t2):
                r["ambiguous_sequence"] = True
                terminal = "AMBIGUOUS"
                amb_note = "Target and SL touched in the same candle."
                break
            if post_stop:
                terminal = "T1_STOP"
                r["post_t1_stop_hit"], r["post_t1_stop_time"] = True, c["timestamp"]
                break
            if hit_sl:
                terminal = "SL"
                break
            if hit_t2:
                terminal = "T2"
                break
            if hit_t1:
                terminal = "T1"
                if t2 is None:
                    break

        if terminal == "INVALIDATED":
            r["verdict"] = "INVALIDATED — STOP BREACHED BEFORE ENTRY"
            r["status"] = "INVALIDATED — SETUP CANCELLED"
            r["reasons"].append(amb_note)
            r["max_price_seen"] = round(max((c["high"] for c in eligible), default=0.0), 2)
            r["min_price_seen"] = round(min((c["low"] for c in eligible), default=0.0), 2)
            return self._add_structure(r, eligible)

        if r["entry_triggered"] and fill >= t1:
            r["max_price_seen"] = round(max(highs), 2) if highs else round(fill, 2)
            r["min_price_seen"] = round(min(lows), 2) if lows else round(fill, 2)
            r["verdict"] = "GAP ENTRY — TARGET ALREADY PASSED"
            r["status"] = "INVALID SETUP"
            r["reasons"].append(f"Actual entry fill {fmt(fill)} was at or beyond T1 {fmt(t1)}")
            return self._add_structure(r, eligible)

        if not r["entry_triggered"]:
            recent, latest, previous, vr = self._structure(eligible)
            r["immediate_support"] = round(min(c["low"] for c in recent[-4:]), 2)
            r["immediate_resistance"] = round(max(c["high"] for c in recent[-4:]), 2)
            r["warning_level"] = round(entry, 2)
            r["structure_exit"] = round(sl, 2)
            r["volume_ratio"] = round(vr, 2)
            r["verdict"] = "WAIT — ENTRY NOT TRIGGERED"
            r["status"] = "WAITING"
            r["reasons"] = ["Price has not touched entry since signal time"]
            return r

        r["max_price_seen"] = round(max(highs), 2)
        r["min_price_seen"] = round(min(lows), 2)
        r["mfe"] = round(max(0.0, max(highs) - fill), 2)
        r["mae"] = round(max(0.0, fill - min(lows)), 2)

        if terminal in ("AMBIGUOUS", "ENTRY_UNCLEAR"):
            r.update(verdict="AMBIGUOUS SEQUENCE", status="MANUAL REVIEW")
            r["reasons"] += [amb_note]
        elif terminal == "T2":
            r.update(verdict="T2 HIT", status="SUCCESS — T2 CONVERTED", live_score=100.0,
                     live_t1_chance=99.0, live_t2_chance=99.0, live_sl_risk=1.0)
        elif terminal == "T1":
            r.update(verdict="T1 HIT", status="SUCCESS — T1 CONVERTED", live_score=95.0,
                     live_t1_chance=99.0, live_sl_risk=1.0,
                     live_t2_chance=0.0 if t2 is None
                     else clamp(safe_float(signal.get("original_t2_chance"), 50.0) + 15))
        elif terminal == "T1_STOP":
            r.update(verdict="T1 HIT — STOPPED AFTER T1",
                     status=f"T1 BANKED — {self.policy} STOP HIT",
                     live_score=60.0, live_t1_chance=99.0, live_t2_chance=1.0, live_sl_risk=1.0)
        elif terminal == "SL":
            r.update(verdict="SL HIT", status="FAILED — ORIGINAL SL HIT", live_score=0.0,
                     live_t1_chance=1.0, live_t2_chance=1.0, live_sl_risk=99.0)
        else:
            self._dynamic(r, signal, eligible, short)
            return self._add_structure(r, eligible)
        return self._add_structure(r, eligible)

    def _dynamic(self, r, signal, eligible, short):
        recent, latest, previous, vr = self._structure(eligible)
        cmp_value = r["cmp"]
        entry, sl, t1 = signal["entry"], signal["sl"], signal["t1"]
        fill = r["fill_price"] or entry
        score, reasons = 50.0, []
        orig = signal.get("original_score", 0) or 0
        if orig > 0:
            score += (max(0.0, min(100.0, orig)) - 50.0) * 0.2

        risk = fill - sl
        dist = (cmp_value - fill) / risk if risk > 0 else 0.0
        score += max(-12.0, min(10.0, dist * 20.0))
        if dist > 0:
            reasons.append("Price is beyond fill in trade direction")
        elif dist < -0.1:
            reasons.append("Price has fallen back to or past fill")

        gap = abs(fill - entry)
        if gap > 0.005:
            gap_pct = (gap / risk * 100.0) if risk > 0 else 0.0
            reasons.append(f"Fill is {gap:.2f} {'above' if fill > entry else 'below'} entry ({gap_pct:.0f}% of risk)")

        if is_green(latest):
            score += 5
            reasons.append("Latest candle supports the trade")
        elif is_red(latest):
            score -= 5
            reasons.append("Latest candle is against the trade")

        if vr >= 1.5:
            if is_green(latest):
                score += 6
                reasons.append(f"Volume expansion with the trade ({vr:.1f}x)")
            elif is_red(latest):
                score -= 8
                reasons.append(f"Volume expansion against the trade ({vr:.1f}x)")

        if t1 != fill and (cmp_value - fill) / (t1 - fill) >= 0.5:
            score += 6
            reasons.append("Over halfway to T1")

        if risk > 0 and (cmp_value - sl) / risk < 0.3:
            score -= 10
            reasons.append("Price is close to stop loss")

        if latest["close"] < previous["low"]:
            score -= 6
            reasons.append("Closed beyond previous candle's adverse extreme")

        score = max(0.0, min(100.0, score))
        for limit, verdict, status in (
            (82, "PASS — STRONG HOLD", "ACTIVE"),
            (68, "PASS — ACTIVE HOLD", "ACTIVE"),
            (55, "HOLD WITH CAUTION", "ACTIVE — CAUTION"),
            (42, "EXIT WARNING", "EXIT WARNING"),
        ):
            if score >= limit:
                break
        else:
            verdict, status = "EXIT — BREAKOUT FAILED", "FAILED TO CONVERT"

        r["verdict"], r["status"] = verdict, status
        r["live_score"] = round(score, 1)
        r["live_t1_chance"] = clamp(safe_float(signal.get("original_t1_chance"), 50.0) + (score - 60) * 0.65)
        r["live_t2_chance"] = clamp(safe_float(signal.get("original_t2_chance"), 50.0) + (score - 60) * 0.45)
        r["live_sl_risk"] = clamp(safe_float(signal.get("original_sl_chance"), 50.0) - (score - 60) * 0.45)
        r["reasons"] += reasons

    def _validate_short(self, signal, eligible, all_candles, ltp):
        inv_signal = dict(signal, direction="LONG", entry=-signal["entry"], sl=-signal["sl"],
                          t1=-signal["t1"],
                          t2=None if signal["t2"] is None else -signal["t2"])

        def inv(c):
            return {"timestamp": c["timestamp"], "dt": c["dt"], "open": -c["open"],
                    "high": -c["low"], "low": -c["high"], "close": -c["close"],
                    "volume": c["volume"]}

        r = self._validate_long(inv_signal, [inv(c) for c in eligible],
                                [inv(c) for c in all_candles],
                                -ltp if ltp is not None else None, short=True)

        def flip(v):
            # V3.1: avoid "-0.0" in journal/CSV when a level is unset (0.0).
            return round(-v, 2) if v else 0.0

        for k in ("max_price_seen", "min_price_seen", "immediate_support",
                  "immediate_resistance", "warning_level", "structure_exit", "fill_price"):
            r[k] = flip(r[k])
        r["max_price_seen"], r["min_price_seen"] = r["min_price_seen"], r["max_price_seen"]
        r["immediate_support"], r["immediate_resistance"] = (
            r["immediate_resistance"], r["immediate_support"])
        r["cmp"] = round(ltp if ltp is not None else all_candles[-1]["close"], 2)
        return r


# ------------------------------------------------------------
# Pattern, Decision & Journal Intelligence (read-only layer)
# ------------------------------------------------------------

def hourly_pattern_context(hourly_rows, direction, source="HISTORICAL"):
    """Describe completed 1H context; never modifies the frozen quality grade."""
    rows = sorted((x for x in (hourly_rows or []) if isinstance(x, dict)
                   and isinstance(x.get("dt"), datetime)), key=lambda x: x["dt"])
    if not rows:
        return {"trend": "UNKNOWN", "strength": "UNKNOWN", "alignment": "UNKNOWN",
                "source": "UNAVAILABLE", "bars": 0, "structure": "UNKNOWN",
                "ema20": None, "ema50": None, "ema20_slope_pct": None,
                "rsi14": None, "note": "No completed hourly candles"}
    closes = [_num(x.get("close")) for x in rows]
    if any(x is None or x <= 0 for x in closes):
        return {"trend": "UNKNOWN", "strength": "UNKNOWN", "alignment": "UNKNOWN",
                "source": source, "bars": len(rows), "structure": "UNKNOWN",
                "ema20": None, "ema50": None, "ema20_slope_pct": None,
                "rsi14": None, "note": "Invalid hourly close data"}
    e20, e50 = _ema(closes, 20), _ema(closes, 50)
    slope = None
    if len(closes) >= 25:
        old = _ema(closes[:-5], 20)
        if old and e20:
            slope = (e20 / old - 1.0) * 100.0
    if e20 is None:
        trend = "UNKNOWN"
    elif e50 is not None and closes[-1] > e20 > e50 and (slope or 0) > 0:
        trend = "BULLISH"
    elif e50 is not None and closes[-1] < e20 < e50 and (slope or 0) < 0:
        trend = "BEARISH"
    elif closes[-1] > e20 and (slope or 0) > 0:
        trend = "BULLISH"
    elif closes[-1] < e20 and (slope or 0) < 0:
        trend = "BEARISH"
    else:
        trend = "SIDEWAYS"
    recent = rows[-6:]
    highs = [x["high"] for x in recent if _num(x.get("high")) is not None]
    lows = [x["low"] for x in recent if _num(x.get("low")) is not None]
    structure = "UNKNOWN"
    if len(highs) >= 4 and len(lows) >= 4:
        hh = highs[-1] > highs[-3] and highs[-2] > highs[-4]
        hl = lows[-1] > lows[-3] and lows[-2] > lows[-4]
        lh = highs[-1] < highs[-3] and highs[-2] < highs[-4]
        ll = lows[-1] < lows[-3] and lows[-2] < lows[-4]
        structure = "HH/HL" if hh and hl else "LH/LL" if lh and ll else "MIXED"
    rsi = _rsi(closes[-100:], 14)
    aligned = (trend == "BULLISH" and direction == "LONG") or (trend == "BEARISH" and direction == "SHORT")
    opposed = (trend == "BEARISH" and direction == "LONG") or (trend == "BULLISH" and direction == "SHORT")
    alignment = "ALIGNED" if aligned else "COUNTER_TREND" if opposed else "NEUTRAL" if trend == "SIDEWAYS" else "UNKNOWN"
    if trend == "SIDEWAYS":
        strength = "SIDEWAYS"
    elif slope is None or abs(slope) < 0.08:
        strength = "WEAK"
    elif abs(slope) >= 0.35 and len(rows) >= 50:
        strength = "STRONG"
    else:
        strength = "MODERATE"
    return {"trend": trend, "strength": strength, "alignment": alignment,
            "source": source, "bars": len(rows), "structure": structure,
            "ema20": round(e20, 4) if e20 is not None else None,
            "ema50": round(e50, 4) if e50 is not None else None,
            "ema20_slope_pct": round(slope, 4) if slope is not None else None,
            "rsi14": round(rsi, 2) if rsi is not None else None,
            "note": "Completed hourly bars only; context does not alter base grade"}


def decision_consistency_audit(features, quality, guardrails, report, signal):
    """Separate directional thesis, setup quality, and entry readiness; expose conflicts."""
    f, q, g, r, s = features or {}, quality or {}, guardrails or {}, report or {}, signal or {}
    direction = str(f.get("direction", q.get("direction", s.get("direction", "UNKNOWN")))).upper()
    qscore = _num(q.get("score"))
    entry = _num(g.get("entry_readiness_score", g.get("entry_score")))
    if entry is None:
        entry = _num(f.get("entry_readiness_score"))
    breakout = f.get("breakout_confirmed") is True
    retest = f.get("retest_confirmed") is True
    macd = f.get("macd_confirmed")
    macd_label = "UNKNOWN" if macd is None else ("ALIGNED" if macd is True else "CONFLICT")
    side = str(s.get("direction", "UNKNOWN")).upper()
    thesis = "DIRECTIONAL BIAS " + direction
    readiness = "ENTRY READINESS UNKNOWN" if entry is None else ("ENTRY READY" if entry >= 70 else "ENTRY DEVELOPING" if entry >= 50 else "ENTRY NOT READY")
    if breakout and retest:
        confirmation = "BREAKOUT + RETEST CONFIRMED"
    elif breakout:
        confirmation = "BREAKOUT CONFIRMED; RETEST PENDING"
    elif retest:
        confirmation = "RETEST FLAGGED; BREAKOUT NOT CONFIRMED (CHECK LEVEL LOGIC)"
    else:
        confirmation = "BREAKOUT AND RETEST UNCONFIRMED"
    conflicts = []
    if direction in ("BULLISH", "BEARISH") and side in ("LONG", "SHORT"):
        expected = "BULLISH" if side == "LONG" else "BEARISH"
        if direction != expected:
            conflicts.append(f"Directional thesis ({direction}) conflicts with signal side ({side})")
    if macd_label == "CONFLICT":
        conflicts.append(f"MACD is opposing/uncorroborated against {direction} directional thesis")
    if qscore is not None and qscore < 50:
        conflicts.append(f"Technical setup quality is weak ({qscore:.0f}/100); this does not negate directional bias")
    if entry is not None and entry < 50:
        conflicts.append(f"Entry readiness is low ({entry:.0f}/100); direction alone is not an entry trigger")
    return {
        "directional_thesis": thesis, "technical_quality": qscore, "entry_readiness": entry,
        "entry_state": readiness, "confirmation_state": confirmation,
        "macd_state": macd_label, "conflicts": conflicts,
        "breakout_confirmed": breakout, "retest_confirmed": retest,
    }


def pattern_decision_intelligence(features, quality, guardrails, report):
    """Explain setup evidence and outcome contributors without claiming causation."""
    f, q, g, r = features or {}, quality or {}, guardrails or {}, report or {}
    direction = str(f.get("direction", q.get("direction", "LONG"))).upper()
    components = q.get("components", {}) or {}
    strengths, weaknesses, patterns, tags = [], [], [], list(g.get("tags", []))

    # Trend / timeframe structure
    t1h, t15, t5 = (str(f.get(k, "UNKNOWN")).upper() for k in ("trend_1h", "trend_15m", "trend_5m"))
    aligned = ("BULL" in t1h and "BULL" in t15 and "BULL" in t5) if direction == "LONG" else ("BEAR" in t1h and "BEAR" in t15 and "BEAR" in t5)
    counter = f.get("trend_1h_alignment") == "COUNTER_TREND"
    if aligned:
        strengths.append("5m/15m/1H trend alignment supports the signal")
        patterns.append("MULTI-TIMEFRAME ALIGNMENT")
        tags.append("MTF_ALIGNED")
    elif counter:
        weaknesses.append("1H context conflicts with the trade direction")
        patterns.append("HIGHER-TIMEFRAME COUNTER-TREND")
        tags.append("HTF_CONFLICT")
    else:
        weaknesses.append("Timeframe trend alignment is partial or unavailable")
        tags.append("MTF_PARTIAL")

    # Short-term EMA structure
    e9, e20 = _num(f.get("ema9")), _num(f.get("ema20"))
    if e9 is not None and e20 is not None:
        if (e9 > e20 if direction == "LONG" else e9 < e20):
            strengths.append("EMA9/EMA20 short-term structure agrees with direction")
            tags.append("EMA_TREND_SUPPORT")
        else:
            weaknesses.append("EMA9/EMA20 structure opposes direction")
            tags.append("EMA_CONFLICT")

    # VWAP positioning
    price, vwap = _num(f.get("price")), _num(f.get("vwap"))
    if price is not None and vwap is not None:
        if (price >= vwap if direction == "LONG" else price <= vwap):
            strengths.append("Price is on the favorable side of VWAP")
            tags.append("VWAP_SUPPORT")
        else:
            weaknesses.append("Price is on the adverse side of VWAP")
            tags.append("VWAP_CONFLICT")

    # Momentum and participation
    rsi, rvol = _num(f.get("rsi")), _num(f.get("rvol"))
    if f.get("macd_confirmed") is True:
        strengths.append("MACD momentum confirms direction")
        tags.append("MACD_CONFIRMATION")
    elif f.get("macd_confirmed") is False:
        weaknesses.append("MACD histogram does not confirm direction")
        tags.append("MACD_CONFLICT")
    if rvol is not None:
        if rvol >= 1.4:
            strengths.append(f"Participation is elevated (RVOL {rvol:.2f}x)")
            tags.append("STRONG_VOLUME")
        elif rvol < 0.8:
            weaknesses.append(f"Participation is weak (RVOL {rvol:.2f}x)")
            tags.append("WEAK_RVOL")
    if rsi is not None:
        if (52 <= rsi <= 68 if direction == "LONG" else 32 <= rsi <= 48):
            strengths.append(f"RSI {rsi:.1f} is in the directional momentum zone")
            tags.append("RSI_MOMENTUM")
        elif (rsi > 74 if direction == "LONG" else rsi < 26):
            weaknesses.append(f"RSI {rsi:.1f} suggests momentum may be stretched")
            tags.append("RSI_EXTREME")

    # Expanded price action engines: breakout score and candle candidates.
    bp = f.get("breakout_strength", {}) or {}; cp = f.get("candlestick_patterns", {}) or {}
    if bp.get("score") is not None:
        patterns.append("BREAKOUT STRENGTH: " + str(bp.get("label")))
        if bp.get("score", 0) >= 70: strengths.append(f"Breakout strength {bp.get('score')}/100 ({bp.get('label')})")
        elif bp.get("score", 0) < 50: weaknesses.append(f"Breakout evidence weak/fragile ({bp.get('score')}/100)")
    for pat in cp.get("detected", []): patterns.append("CANDLE: " + pat); tags.append("CANDLE_PATTERN_" + pat.replace(" ", "_").replace("-", "_"))
    # Price pattern confirmation
    if f.get("breakout_confirmed") is True:
        patterns.append("BREAKOUT CONFIRMED")
        strengths.append("Breakout evidence is detected")
        tags.append("BREAKOUT")
    if f.get("retest_confirmed") is True:
        patterns.append("BREAKOUT RETEST")
        strengths.append("Retest-and-hold evidence is detected")
        tags.append("RETEST")
    clv = _num(f.get("candle_close_location"))
    if clv is not None:
        favorable = clv >= 0.75 if direction == "LONG" else clv <= 0.25
        mild = clv >= 0.45 if direction == "LONG" else clv <= 0.55
        if favorable:
            strengths.append("Signal candle closes near its directional extreme")
            tags.append("STRONG_CANDLE_CLOSE")
        elif mild:
            weaknesses.append("Signal candle close is not strongly directional")
            tags.append("WEAK_CANDLE_CLOSE")

    rr = _num(f.get("rr_t1"))
    if rr is not None:
        if rr >= 2.0:
            strengths.append(f"T1 reward/risk is attractive ({rr:.2f}R)")
            tags.append("GOOD_RR")
        elif rr < 1.2:
            weaknesses.append(f"T1 reward/risk is below the minimum ({rr:.2f}R)")
            tags.append("POOR_RR")
    atr = _num(f.get("atr_pct"))
    if atr is not None and atr > ATR_WARN_PCT:
        weaknesses.append(f"5m volatility is elevated (ATR {atr:.2f}%)")
        tags.append("VOLATILITY_SPIKE")
    ext = _num(f.get("extension_pct"))
    if ext is not None and ext > EXTENSION_WARN_PCT:
        weaknesses.append(f"Price is extended from EMA20 ({ext:.2f}%) — late-entry risk")
        tags.append("LATE_ENTRY")

    # Component score context (scoring is heuristic, not a probability).
    max_by_map = {"trend": 20, "momentum": 15, "volume": 15, "price_action": 15, "vwap": 10,
                  "market_sector": 10, "risk_reward": 10, "candle": 5}
    for name, val in components.items():
        n = _num(val)
        if n is None: continue
        max_by = max_by_map.get(name)
        if name == "market_sector" and f.get("market_breadth") is None and f.get("sector_strength") is None:
            continue  # unscored context is not a "weakness"
        if max_by and n >= max_by * 0.75:
            strengths.append(f"{name.replace('_', ' ').title()} component scored strongly ({n:g}/{max_by})")
        elif max_by and n <= max_by * 0.25:
            weaknesses.append(f"{name.replace('_', ' ').title()} component is weak ({n:g}/{max_by})")

    # Lifecycle/outcome contribution — observed path only, no causal claims.
    verdict = str(r.get("verdict", "UNKNOWN")).upper()
    excursion = r.get("excursion_intelligence", {}) or {}
    mfe_r, mae_r = _num(excursion.get("mfe_r")), _num(excursion.get("mae_r"))
    outcome_notes = []

    def _exc_notes():
        if mfe_r is not None: outcome_notes.append(f"Maximum favorable excursion: {mfe_r:.2f}R")
        if mae_r is not None: outcome_notes.append(f"Maximum adverse excursion: {mae_r:.2f}R")

    if verdict in ("T2 HIT", "SL HIT"):
        outcome_notes.append("Resolved outcome: " + verdict + ". This is an observed result, not proof of a single cause.")
        _exc_notes()
        tags.append("RESOLVED_T2" if verdict == "T2 HIT" else "RESOLVED_SL")
    elif verdict.startswith("T1 HIT — STOPPED AFTER T1"):
        outcome_notes.append("Lifecycle records a stop after T1; this is distinct from a full T2 win.")
        _exc_notes()
        tags.append("T1_STOPPED_AFTER")
    elif verdict == "T1 HIT":
        outcome_notes.append("T1 was reached; the trade is not treated as a fully resolved win unless the lifecycle confirms closure.")
        _exc_notes()
        tags.append("T1_REACHED")
    elif "AMBIGUOUS" in verdict:
        outcome_notes.append("Outcome path is ambiguous; do not attribute success/failure from candle ordering.")
        tags.append("OUTCOME_AMBIGUOUS")
    else:
        outcome_notes.append("Outcome is unresolved/ongoing; listed contributors are setup evidence only.")
    if mfe_r is not None and mae_r is not None:
        if mfe_r >= 1.0 and mae_r < 1.0:
            outcome_notes.append("Observed excursion favored the trade before a full-risk adverse move.")
        elif mae_r >= 1.0:
            outcome_notes.append("Observed adverse excursion reached at least 1R; risk pressure was substantial.")

    evidence_keys = {
        "trend_5m": f.get("trend_5m"), "trend_15m": f.get("trend_15m"),
        "trend_1h": f.get("trend_1h"), "ema9": f.get("ema9"),
        "ema20": f.get("ema20"), "macd_confirmed": f.get("macd_confirmed"),
        "rvol": f.get("rvol"), "vwap": f.get("vwap"), "price": f.get("price"),
        "candle_close_location": f.get("candle_close_location"),
        "breakout_confirmed": f.get("breakout_confirmed"),
        "retest_confirmed": f.get("retest_confirmed"), "rr_t1": f.get("rr_t1"),
        "atr_pct": f.get("atr_pct"), "extension_pct": f.get("extension_pct"),
    }
    available = [k for k, v in evidence_keys.items() if v is not None]
    unavailable = [k for k, v in evidence_keys.items() if v is None]
    major = ("trend_5m", "trend_15m", "trend_1h", "ema9", "ema20", "macd_confirmed",
             "rvol", "vwap", "price", "candle_close_location")
    major_missing = [k for k in major if evidence_keys.get(k) is None]
    weakness_status = "NO_CONFLICTS_DETECTED" if not weaknesses and not major_missing else "CONFLICTS_OR_MISSING_EVIDENCE"
    return {
        "patterns": list(dict.fromkeys(patterns)),
        "strengths": list(dict.fromkeys(strengths))[:12],
        "weaknesses": list(dict.fromkeys(weaknesses))[:12],
        "outcome_notes": outcome_notes,
        "cause_tags": sorted(set(tags)),
        "evidence_available": available,
        "evidence_unavailable": unavailable,
        "major_evidence_missing": major_missing,
        "evidence_coverage_pct": round(len(available) / max(1, len(evidence_keys)) * 100),
        "weakness_status": weakness_status,
        "breakout_level": _num(f.get("breakout_level")),
        "retest_level": _num(f.get("retest_level")),
        "breakout_strength": bp, "candlestick_patterns": cp,
        "components": components,
        "quality_score": _num(q.get("score")),
        "quality_grade": q.get("grade"),
        "quality_action": q.get("action"),
        "decision_guardrails": list(g.get("warnings", [])),
        "disclaimer": "Contributor labels are evidence-based heuristics, not causal proof or a win-probability forecast.",
    }


def market_structure_engine(candles, direction):
    """Recent swing/range heuristic. Expects COMPLETED candles only."""
    rows = [c for c in (candles or []) if all(_num(c.get(k)) is not None for k in ("open", "high", "low", "close"))]
    if len(rows) < 12:
        return {"status": "INSUFFICIENT_DATA", "regime": "UNKNOWN", "structure": "UNKNOWN",
                "trend_strength": "UNKNOWN", "breakout": None, "range_high": None,
                "range_low": None, "directional_alignment": None,
                "notes": ["Need at least 12 valid OHLC candles"]}
    cs = [float(c["close"]) for c in rows]
    hs = [float(c["high"]) for c in rows]
    ls = [float(c["low"]) for c in rows]
    n = min(24, len(rows))
    base = cs[-n]                                   # V3.1: was base[0] -> TypeError on a float
    move = ((cs[-1] - base) / base * 100) if base else 0.0
    avg_rng = sum(h - l for h, l in zip(hs[-n:], ls[-n:])) / n / cs[-1] * 100 if cs[-1] else 0.0
    regime = ("SIDEWAYS / RANGE" if abs(move) < max(.35, avg_rng * .45)
              else "TRENDING UP" if move > 0 else "TRENDING DOWN")
    strength = ("STRONG" if abs(move) >= max(1.0, avg_rng * 1.2)
                else "MODERATE" if abs(move) >= max(.4, avg_rng * .5) else "WEAK")
    hh = hs[-1] > hs[-4] and hs[-2] > hs[-6]
    hl = ls[-1] > ls[-4] and ls[-2] > ls[-6]
    lh = hs[-1] < hs[-4] and hs[-2] < hs[-6]
    ll = ls[-1] < ls[-4] and ls[-2] < ls[-6]
    struct = "HH/HL" if hh and hl else "LH/LL" if lh and ll else "MIXED"
    prior_hi = max(hs[-n:-3])
    prior_lo = min(ls[-n:-3])
    breakout = cs[-1] > prior_hi if direction == "LONG" else cs[-1] < prior_lo
    aligned = (regime == "TRENDING UP" and direction == "LONG") or (regime == "TRENDING DOWN" and direction == "SHORT")
    return {"status": "OK", "regime": regime, "structure": struct, "trend_strength": strength,
            "move_pct": round(move, 3), "avg_bar_range_pct": round(avg_rng, 3),
            "range_high": round(prior_hi, 4), "range_low": round(prior_lo, 4),
            "breakout": bool(breakout), "directional_alignment": aligned,
            "notes": ["Simple recent swing/range heuristic; not a formal pivot or order-flow model"]}


def entry_quality_engine(features, signal, structure):
    f, sig = features or {}, signal or {}
    d = str(sig.get("direction", f.get("direction", "LONG"))).upper()
    score = 0
    plus, risks, tags = [], [], []
    p, e = _num(f.get("price")), _num(sig.get("entry"))
    e = e if e is not None else p

    if p and e:
        deviation = abs(p - e) / e * 100
        if deviation <= .35:
            score += 20
            plus.append(f"Near signal entry ({deviation:.2f}%)")
            tags.append("ENTRY_NEAR_SIGNAL")
        elif deviation <= .8:
            score += 12
            risks.append(f"Moderate entry deviation ({deviation:.2f}%)")
        else:
            score += 3
            risks.append(f"Entry deviation/chase risk ({deviation:.2f}%)")
            tags.append("ENTRY_DEVIATION")
    else:
        risks.append("Entry deviation unavailable")

    ext = _num(f.get("extension_pct"))
    if ext is not None:
        if ext <= 0.4:
            score += 20
            plus.append(f"EMA extension {ext:.2f}% (tight)")
        elif ext <= EXTENSION_WARN_PCT:
            score += 12
            plus.append(f"EMA extension {ext:.2f}% (acceptable)")
        else:
            score += 2
            risks.append(f"EMA extension {ext:.2f}% (late-entry risk)")
            tags.append("LATE_ENTRY")
    else:
        risks.append("EMA extension unavailable")

    vwap = _num(f.get("vwap"))
    if p is not None and vwap is not None:
        ok = p >= vwap if d == "LONG" else p <= vwap
        if ok:
            score += 15
            plus.append("VWAP supports entry")
        else:
            risks.append("VWAP conflicts with entry")
    else:
        risks.append("VWAP position unavailable")

    rr = _num(f.get("rr_t1"))
    if rr is not None:
        score += 20 if rr >= 2 else 12 if rr >= 1.5 else 5 if rr >= 1.2 else 0
        (plus if rr >= 1.5 else risks).append(f"T1 reward/risk {rr:.2f}R")
    else:
        risks.append("T1 reward/risk unavailable")

    if f.get("trend_1h_alignment") == "ALIGNED":
        score += 15
        plus.append("1H context aligned")
    elif f.get("trend_1h_alignment") == "COUNTER_TREND":
        risks.append("1H trend conflicts")
    else:
        risks.append("MTF evidence incomplete")

    rv = _num(f.get("rvol"))
    if rv is not None:
        score += 10 if rv >= 1.4 else 6 if rv >= 1 else 0
        (plus if rv >= 1.4 else risks).append(f"RVOL {rv:.2f}x")
    else:
        risks.append("RVOL unavailable")

    align = (structure or {}).get("directional_alignment")
    if align is True:
        score += 10
        plus.append("Market regime directionally aligned")
    elif align is False:
        risks.append("Market regime conflicts")
    else:
        risks.append("Regime unavailable")

    score = max(0, min(100, score))
    label = "HIGH" if score >= 80 else "MODERATE" if score >= 60 else "LOW" if score >= 40 else "POOR"
    return {"score": score, "label": label, "strengths": plus, "risks": risks,
            "tags": sorted(set(tags)),
            "note": "Heuristic entry assessment, not probability or financial advice"}


def failure_intelligence(report, features):
    verdict = str((report or {}).get('verdict', 'UNKNOWN')).upper()
    f = features or {}
    candidates, tags = [], []
    if 'SL HIT' in verdict or 'FAILED' in verdict:
        candidates.append('SL outcome recorded; candidate factors are hypotheses, not proven causes')
        if f.get('trend_1h_alignment') == 'COUNTER_TREND':
            candidates.append('Higher-timeframe conflict'); tags.append('FAIL_HTF_CONFLICT')
        rv = _num(f.get('rvol'))
        if rv is not None and rv < .8:
            candidates.append('Low volume participation'); tags.append('FAIL_LOW_VOLUME')
        ex = _num(f.get('extension_pct'))
        if ex is not None and ex > EXTENSION_WARN_PCT:
            candidates.append('Late/extended entry risk'); tags.append('FAIL_LATE_ENTRY')
        if f.get('macd_confirmed') is False:
            candidates.append('MACD directional confirmation absent'); tags.append('FAIL_MOMENTUM')
        if not tags:
            candidates.append('Insufficient feature evidence to isolate a failure contributor')
    elif 'AMBIGUOUS' in verdict:
        candidates = ['Ambiguous candle sequence; manual review required']; tags = ['OUTCOME_AMBIGUOUS']
    elif 'T1 HIT' in verdict or 'T2 HIT' in verdict:
        candidates = ['Target outcome recorded; contributing factors are descriptive, not causal']
    else:
        candidates = ['No terminal failure outcome; attribution not applicable']
    return {'verdict': verdict, 'candidate_contributors': candidates, 'tags': tags,
            'certainty': 'LOW — heuristic attribution'}


def v3_intelligence_engine(features, signal, report, candles):
    d = str((signal or {}).get('direction', (features or {}).get('direction', 'LONG'))).upper()
    structure = market_structure_engine(candles, d)
    entry = entry_quality_engine(features, signal, structure)
    failure = failure_intelligence(report, features)
    quality = _num((report or {}).get('technical_quality', {}).get('score'), 0) or 0
    rank = round(quality * .6 + entry['score'] * .4, 1)
    return {'market_structure': structure, 'entry_quality': entry, 'failure_intelligence': failure,
            'rank_score': rank,
            'rank_label': 'TOP SETUP' if rank >= 80 else 'WATCHLIST' if rank >= 60 else 'WAIT / REVIEW',
            'disclaimer': 'Rule-based analytics; not predictive and no guaranteed outcomes.'}


def decision_guardrails(features, direction):
    f = features or {}
    warnings, tags = [], []
    rvol, rr = _num(f.get("rvol")), _num(f.get("rr_t1"))
    if rvol is None:
        warnings.append("RVOL UNKNOWN — volume baseline unavailable")
    elif rvol < 0.8:
        warnings.append("LOW RVOL — participation is weak"); tags.append("WEAK_RVOL")
    if rr is None or rr < 1.2:
        warnings.append("POOR R:R — minimum 1.2:1 not met"); tags.append("POOR_RR")
    if f.get("trend_1h_alignment") == "COUNTER_TREND":
        warnings.append("1H COUNTER-TREND — require stronger 5m confirmation"); tags.append("HTF_CONFLICT")
    if f.get("trend_1h") in ("SIDEWAYS", "NEUTRAL"):
        warnings.append("1H SIDEWAYS / NEUTRAL — trend edge is limited"); tags.append("CHOP_ZONE")
    if f.get("vwap") is not None and f.get("price") is not None:
        conflict = f["price"] < f["vwap"] if direction == "LONG" else f["price"] > f["vwap"]
        if conflict:
            warnings.append("VWAP CONFLICT — price is on the adverse side"); tags.append("VWAP_CONFLICT")
    if f.get("ema9") is not None and f.get("ema20") is not None:
        conflict = f["ema9"] < f["ema20"] if direction == "LONG" else f["ema9"] > f["ema20"]
        if conflict:
            warnings.append("EMA CONFLICT — short-term trend opposes setup"); tags.append("EMA_CONFLICT")
    atr = _num(f.get("atr_pct"))
    if atr is not None and atr > ATR_WARN_PCT:
        warnings.append(f"5m VOLATILITY ELEVATED (ATR {atr:.2f}%) — widen monitoring, not stop levels"); tags.append("VOLATILITY_SPIKE")
    ext = _num(f.get("extension_pct"))
    if ext is not None and ext > EXTENSION_WARN_PCT:
        warnings.append("EXTENDED FROM EMA20 — late-entry risk"); tags.append("LATE_ENTRY")
    if f.get("liquidity_ok") is False:
        warnings.append("LOW TURNOVER — fills/slippage risk"); tags.append("LOW_LIQUIDITY")
    if f.get("data_fresh") is not True:
        warnings.append("DATA NOT CONFIRMED FRESH — stand down"); tags.append("STALE_DATA")
    return {"warnings": warnings, "tags": sorted(set(tags)),
            "decision": "STAND DOWN" if any(x in tags for x in ("STALE_DATA", "POOR_RR")) else
                        "CAUTION" if warnings else "NO EXTRA WARNING"}


def _journal_truth(value):
    return str(value or "").strip().lower() in ("true", "1", "yes", "y")

def _journal_outcome_r(row):
    """Derive only outcomes supported by journal evidence; never turn T1-touch into a win when T2 exists."""
    r = _num(row.get("realized_r"))
    if r is not None:
        return r, "RESOLVED"
    verdict = str(row.get("verdict") or "").strip().upper()
    if "AMBIGUOUS" in verdict or _journal_truth(row.get("ambiguous_sequence")):
        return None, "AMBIGUOUS"
    if "INVALIDATED" in verdict or "SETUP CANCELLED" in verdict:
        return None, "INVALIDATED"
    if verdict.startswith("EXPIRED — NO ENTRY"):
        return None, "NO_ENTRY"
    if verdict.startswith("SESSION END — POSITION UNRESOLVED"):
        return None, "UNRESOLVED_CLOSE"
    entry = _num(row.get("fill_price")) or _num(row.get("entry"))
    sl = _num(row.get("sl"))
    t1 = _num(row.get("t1"))
    t2 = _num(row.get("t2"))
    risk = abs(entry - sl) if entry is not None and sl is not None else 0.0
    if verdict == "T2 HIT" or _journal_truth(row.get("t2_hit")):
        if risk > 0 and t2 is not None and entry is not None:
            return abs(t2-entry)/risk, "RESOLVED"
        return None, "PENDING"
    if verdict == "SL HIT" or (_journal_truth(row.get("sl_hit")) and _journal_truth(row.get("entry_triggered"))):
        return -1.0, "RESOLVED"
    if "T1 HIT — STOPPED" in verdict:
        policy = str(row.get("post_t1_policy") or "").upper()
        if policy == "BREAKEVEN": return 0.0, "RESOLVED"
        if policy == "ORIGINAL_SL": return -1.0, "RESOLVED"
        return None, "PENDING"
    if verdict == "T1 HIT" and (t2 is None or t2 <= 0):
        if risk > 0 and t1 is not None and entry is not None:
            return abs(t1-entry)/risk, "RESOLVED"
    if _journal_truth(row.get("t1_hit")):
        return None, "PARTIAL_T1"
    return None, "PENDING"

def _journal_signal_records(path):
    """Collapse append-only review events without allowing a later stale/EOD row to erase a terminal outcome."""
    events = {}
    try:
        with path.open("r", newline="", encoding="utf-8-sig") as h:
            for row in csv.DictReader(h):
                sid = (row.get("signal_id") or "").strip()
                if not sid:
                    continue
                events.setdefault(sid, []).append(row)
    except Exception as exc:
        return [], "Journal read error: " + str(exc)
    selected = []
    for sid, rows in events.items():
        rows.sort(key=lambda x: str(x.get("checked_at") or ""))
        latest = dict(rows[-1])
        # Preserve cumulative evidence flags across all review rows.
        for flag in ("entry_triggered", "t1_hit", "t2_hit", "sl_hit", "ambiguous_sequence"):
            latest[flag] = any(_journal_truth(x.get(flag)) for x in rows)
        # Prefer the strongest outcome evidence; later DATA STALE/EOD rows cannot erase it.
        ranked = []
        for row in rows:
            r, state = _journal_outcome_r(row)
            priority = {"RESOLVED": 6, "AMBIGUOUS": 5, "INVALIDATED": 4, "NO_ENTRY": 4,
                        "PARTIAL_T1": 3, "UNRESOLVED_CLOSE": 2, "PENDING": 1}.get(state, 0)
            # terminal evidence first, then timestamp among equivalent states
            ranked.append((priority, str(row.get("checked_at") or ""), row, r, state))
        best = max(ranked, key=lambda x: (x[0], x[1]))
        chosen = dict(latest)
        # Keep latest descriptive metadata, but outcome fields from strongest evidence.
        outcome_row = best[2]
        for field in ("verdict", "status", "realized_r", "fill_price", "entry", "sl", "t1", "t2",
                      "post_t1_policy", "entry_triggered", "t1_hit", "t2_hit", "sl_hit",
                      "ambiguous_sequence", "entry_trigger_time", "t1_hit_time", "t2_hit_time", "sl_hit_time"):
            if field in outcome_row and outcome_row.get(field) not in (None, ""):
                chosen[field] = outcome_row.get(field)
        chosen["_outcome_r"] = best[3]
        chosen["_outcome_state"] = best[4]
        chosen["_events"] = len(rows)
        chosen["_trade_time"] = (chosen.get("signal_date") or "") + " " + (chosen.get("signal_time") or "")
        selected.append(chosen)
    return selected, ""

def journal_analytics(path):
    """Outcome analytics from append-only events, preserving terminal evidence across later refresh rows."""
    result = {"signals": 0, "resolved": 0, "wins": 0, "losses": 0, "scratches": 0,
              "ambiguous": 0, "open_or_unknown": 0, "no_entry": 0, "unresolved_at_close": 0,
              "win_rate": None,
              "avg_win_r": None, "avg_loss_r": None, "expectancy_r": None,
              "profit_factor": None, "max_drawdown_r": None,
              "longest_win_streak": 0, "longest_loss_streak": 0,
              "grade_counts": {}, "notes": []}
    if not path.exists():
        result["notes"].append("Journal file not found")
        return result
    records, error = _journal_signal_records(path)
    if error:
        result["notes"].append(error)
        return result
    outcomes, chronological = [], []
    for row in records:
        result["signals"] += 1
        state = row.get("_outcome_state", "PENDING")
        outcome_r = row.get("_outcome_r")
        if state == "AMBIGUOUS":
            result["ambiguous"] += 1
        elif state == "NO_ENTRY":
            result["no_entry"] += 1
        elif state == "UNRESOLVED_CLOSE":
            result["unresolved_at_close"] += 1
        elif state in ("PENDING", "PARTIAL_T1", "INVALIDATED") or outcome_r is None:
            result["open_or_unknown"] += 1
        else:
            outcomes.append(float(outcome_r))
            chronological.append((row.get("_trade_time") or row.get("signal_time") or row.get("checked_at", ""), float(outcome_r)))
    wins=[x for x in outcomes if x>0]; losses=[x for x in outcomes if x<0]
    result["wins"],result["losses"]=len(wins),len(losses)
    result["scratches"]=len(outcomes)-len(wins)-len(losses)
    result["resolved"]=len(outcomes)
    if outcomes:
        result["win_rate"]=round(len(wins)/len(outcomes)*100,1)
        result["expectancy_r"]=round(sum(outcomes)/len(outcomes),3)
    if wins: result["avg_win_r"]=round(sum(wins)/len(wins),3)
    if losses: result["avg_loss_r"]=round(abs(sum(losses)/len(losses)),3)
    if losses: result["profit_factor"]=round(sum(wins)/abs(sum(losses)),3) if wins else 0.0
    chronological.sort(key=lambda x:x[0])
    equity=peak=max_dd=0.0; cw=cl=lw=ll=0
    for _,value in chronological:
        equity+=value; peak=max(peak,equity); max_dd=max(max_dd,peak-equity)
        if value>0: cw+=1; cl=0
        elif value<0: cl+=1; cw=0
        else: cw=cl=0
        lw,ll=max(lw,cw),max(ll,cl)
    result["max_drawdown_r"]=round(max_dd,3)
    result["longest_win_streak"],result["longest_loss_streak"]=lw,ll
    result["notes"].append("Outcomes are reconciled across all review events per signal; later stale/EOD rows cannot erase a confirmed terminal result.")
    result["notes"].append("T1 reached with T2 still pending is partial, not a completed win. Invalidated-before-entry is not counted as a trade outcome.")
    result["notes"].append("Drawdown and streaks are ordered by signal date/time. Ambiguous and unresolved records are excluded.")
    return result


def setup_history_analytics(path):
    """Historical outcomes grouped by symbol+direction; event rows reconciled per signal."""
    groups={}
    if not path.exists():
        return {"groups":[],"note":"Journal file not found."}
    records,error=_journal_signal_records(path)
    if error: return {"groups":[],"note":error}
    for row in records:
        key=(str(row.get("stock") or "UNKNOWN").strip().upper(),
             str(row.get("direction") or "UNKNOWN").strip().upper())
        g=groups.setdefault(key,{"count":0,"resolved":0,"wins":0,"losses":0,"scratch":0,
            "open":0,"partial_t1":0,"invalidated":0,"no_entry":0,"unresolved_close":0,"ambiguous":0,"t1":0,"t2":0,"sl":0,"rs":[]})
        g["count"]+=1
        g["t1"]+=_journal_truth(row.get("t1_hit"))
        g["t2"]+=_journal_truth(row.get("t2_hit"))
        g["sl"]+=_journal_truth(row.get("sl_hit"))
        state=row.get("_outcome_state","PENDING"); r=row.get("_outcome_r")
        if state=="AMBIGUOUS": g["ambiguous"]+=1
        elif state=="INVALIDATED": g["invalidated"]+=1
        elif state=="PARTIAL_T1": g["partial_t1"]+=1
        elif state=="NO_ENTRY": g["no_entry"]+=1
        elif state=="UNRESOLVED_CLOSE": g["unresolved_close"]+=1
        elif state=="RESOLVED" and r is not None:
            g["resolved"]+=1; g["rs"].append(float(r))
            if r>0:g["wins"]+=1
            elif r<0:g["losses"]+=1
            else:g["scratch"]+=1
        else:g["open"]+=1
    out=[]
    for (symbol,direction),g in sorted(groups.items(),key=lambda kv:(-kv[1]["count"],kv[0])):
        den=max(1,g["resolved"])
        g["win_pct"]=round(g["wins"]/den*100,1) if g["resolved"] else None
        g["loss_pct"]=round(g["losses"]/den*100,1) if g["resolved"] else None
        g["t1_pct"]=round(g["t1"]/max(1,g["count"])*100,1)
        g["t2_pct"]=round(g["t2"]/max(1,g["count"])*100,1)
        g["sl_pct"]=round(g["sl"]/max(1,g["count"])*100,1)
        g["expectancy_r"]=round(sum(g["rs"])/len(g["rs"]),3) if g["rs"] else None
        g.pop("rs",None); g["symbol"],g["direction"]=symbol,direction; out.append(g)
    return {"groups":out,"note":"Reconciled across all journal events per signal. T1-only with T2 pending is partial, invalidated-before-entry is not a trade, and ambiguous sequences are separate. Grouping remains symbol + direction proxy."}


def excursion_metrics(signal, report):
    fill = _num(report.get("fill_price")) or _num(signal.get("entry"))
    risk = abs(fill - _num(signal.get("sl"))) if fill and _num(signal.get("sl")) else 0
    mfe = max(0.0, _num(report.get("mfe"), 0.0) or 0.0)
    mae = max(0.0, _num(report.get("mae"), 0.0) or 0.0)
    return {"mfe_r": round(mfe / risk, 3) if risk else None,
            "mae_r": round(mae / risk, 3) if risk else None,
            "risk_per_share": round(risk, 4) if risk else None,
            "mfe_price": round(mfe, 4), "mae_price": round(mae, 4),
            "left_on_table_r": None,
            "note": "Left-on-table requires a confirmed exit price; use the journal's realized_r column."}


# ------------------------------------------------------------
# Professional FinTech UI Theme & Widgets
# ------------------------------------------------------------

THEME = {
    "bg": "#0B0E14",
    "card": "#131823",
    "border": "#212A3B",
    "text": "#F8FAFC",
    "muted": "#94A3B8",
    "green": "#10B981",
    "green_dark": "#064E3B",
    "blue": "#3B82F6",
    "blue_dark": "#1E3A8A",
    "red": "#EF4444",
    "red_dark": "#7F1D1D",
    "orange": "#F59E0B",
    "purple": "#8B5CF6",
    "input": "#070A0F",
}


def rgba(h):
    return get_color_from_hex(h)


class RoundedPanel(BoxLayout):
    def __init__(self, bg=None, border=None, radius=12, **kw):
        super().__init__(**kw)
        self._r = radius
        with self.canvas.before:
            self._bg_color = Color(*rgba(bg or THEME["card"]))
            self._bg = RoundedRectangle(pos=self.pos, size=self.size, radius=[radius])
            self._line_color = Color(*rgba(border or THEME["border"]))
            self._line = Line(rounded_rectangle=[self.x, self.y, self.width, self.height, radius], width=1)
        self.bind(pos=self._sync, size=self._sync)

    def _sync(self, *_):
        self._bg.pos, self._bg.size = self.pos, self.size
        self._line.rounded_rectangle = [self.x, self.y, self.width, self.height, self._r]


class PolishedButton(Button):
    def __init__(self, accent, **kw):
        super().__init__(**kw)
        self.background_normal = self.background_down = ""
        self.background_color = (0, 0, 0, 0)
        self.color = rgba(THEME["text"])
        self.font_size = "12sp"
        self.bold = True
        self.size_hint_y = None
        self.height = dp(46)
        with self.canvas.before:
            Color(*rgba(accent))
            self._rect = RoundedRectangle(pos=self.pos, size=self.size, radius=[10])
        self.bind(pos=self._sync, size=self._sync)

    def _sync(self, *_):
        self._rect.pos, self._rect.size = self.pos, self.size


class LeftLabel(Label):
    def __init__(self, **kw):
        super().__init__(**kw)
        self.markup = True
        self.halign, self.valign = "left", "middle"
        self.color = rgba(THEME["text"])
        self.bind(size=lambda w, *_: setattr(w, "text_size", w.size))


class AutoHeightLabel(Label):
    """Left-aligned markup label that grows to fit its text (V3.1: replaces the
    fixed-height activity log, which clipped long reports)."""

    def __init__(self, min_height=64, **kw):
        super().__init__(**kw)
        self.markup = True
        self.halign, self.valign = "left", "top"
        self.color = rgba(THEME["text"])
        self.size_hint_y = None
        self._min_h = dp(min_height)
        self.height = self._min_h
        self.bind(width=self._width_changed)
        self.bind(texture_size=self._fit)

    def _width_changed(self, widget, *_):
        widget.text_size = (max(1, widget.width), None)
        Clock.schedule_once(lambda _dt: self._fit(widget, widget.texture_size), 0)

    def _fit(self, _w, ts):
        # Render-integrity guard: height follows actual wrapped texture, not fixed estimates.
        try:
            measured = float(ts[1]) if ts and len(ts) > 1 else 0.0
        except Exception:
            measured = 0.0
        self.height = max(self._min_h, measured + dp(12))


def section_header(text, color):
    return LeftLabel(text=f"[b][color={color}]{text}[/color][/b]",
                     size_hint_y=None, height=dp(26), font_size="13sp")


class StatusBadge(Label):
    def __init__(self, **kw):
        super().__init__(**kw)
        self.markup = True
        self.halign = self.valign = "center"
        self.font_size = "11sp"
        self.size_hint_y = None
        self.height = dp(26)
        self.bind(size=lambda w, *_: setattr(w, "text_size", w.size))
        with self.canvas.before:
            self._c = Color(*rgba(THEME["blue_dark"]))
            self._rect = RoundedRectangle(pos=self.pos, size=self.size, radius=[8])
        self.bind(pos=self._sync, size=self._sync)

    def _sync(self, *_):
        self._rect.pos, self._rect.size = self.pos, self.size

    def update(self, text, bg):
        self.text = f"[b][color={THEME['text']}]{text}[/color][/b]"
        self._c.rgba = rgba(bg)


class Tile(RoundedPanel):
    HEIGHT = 58

    def __init__(self, title, accent):
        super().__init__(orientation="vertical", spacing=dp(2), padding=[dp(8), dp(6)],
                         size_hint_y=None, height=dp(self.HEIGHT), bg="#0D131D", border=accent)
        self.accent = accent
        self.add_widget(LeftLabel(text=f"[color={THEME['muted']}][size=10sp]{title}[/size][/color]",
                                  size_hint_y=None, height=dp(18)))
        self.value = LeftLabel(text="-", size_hint_y=None, height=dp(24))
        self.add_widget(self.value)

    def update(self, value, color=None):
        self.value.text = f"[b][color={color or self.accent}][size=15sp]{value}[/size][/color][/b]"


class ResultTile(RoundedPanel):
    HEIGHT = 48

    def __init__(self, title, accent=None):
        super().__init__(orientation="horizontal", spacing=dp(5), padding=[dp(8), dp(5)],
                         size_hint_y=None, height=dp(self.HEIGHT), bg="#0D131D")
        self.add_widget(LeftLabel(text=f"[color={THEME['text']}][size=11sp]{title}[/size][/color]"))
        self.value = Label(text="—", markup=True, size_hint_x=None, width=dp(60),
                           halign="center", valign="middle", font_size="12sp")
        self.value.bind(size=lambda w, *_: setattr(w, "text_size", w.size))
        self.add_widget(self.value)

    def update(self, state, color=None):
        if state is None or str(state).upper() in ("UNKNOWN", "—", "NONE"):
            self.value.text = f"[b][color={THEME['muted']}]—[/color][/b]"
            return
        truth = state is True or str(state).upper() in ("TRUE", "YES", "1", "HIT")
        text = "YES" if truth else "NO"
        self.value.text = f"[b][color={THEME['green'] if truth else THEME['red']}]{text}[/color][/b]"


class Banner(RoundedPanel):
    def __init__(self):
        super().__init__(orientation="horizontal", spacing=dp(8), padding=[dp(10), dp(8)],
                         size_hint_y=None, height=dp(50), bg="#111B2D", border=THEME["blue"], radius=12)
        self.label = LeftLabel(text="[b]READY FOR VALIDATION[/b]", font_size="13sp")
        self.badge = StatusBadge(size_hint_x=None, width=dp(105))
        self.badge.update("READY", THEME["blue_dark"])
        self.add_widget(self.label)
        self.add_widget(self.badge)

    def update(self, title, badge, bg, border, badge_bg):
        self.label.text = f"[b]{title}[/b]"
        self._bg_color.rgba = rgba(bg)
        self._line_color.rgba = rgba(border)
        self.badge.update(badge, badge_bg)


# ------------------------------------------------------------
# Application UI Architecture
# ------------------------------------------------------------


class DirectionPieChart(BoxLayout):
    """Responsive evidence bars built with a real layout container (fixes blank charts)."""
    def __init__(self, **kwargs):
        kwargs.setdefault("orientation", "vertical")
        kwargs.setdefault("spacing", dp(3))
        kwargs.setdefault("padding", dp(3))
        super().__init__(**kwargs)
        self.items = []
        self.center_title = "Waiting"
        self.subtitle = ""
        self.bind(size=self._redraw)

    def set_data(self, items, center_title, subtitle=""):
        self.items = [(str(n), max(0.0, float(v)), color) for n, v, color in items]
        self.center_title = str(center_title)
        self.subtitle = str(subtitle)
        self._redraw()

    def _redraw(self, *_):
        self.clear_widgets()
        if self.width < dp(70):
            return
        total = sum(v for _, v, _ in self.items)
        # Header is centered and kept separate from bars/legends.
        header = Label(text=self.center_title, color=rgba(THEME["text"]), font_size=dp(11),
                      size_hint=(1, None), height=dp(24), halign="center", valign="middle")
        header.text_size = (self.width-dp(8), dp(24))
        self.add_widget(header)
        if not self.items or total <= 0:
            msg = Label(text=self.subtitle or "Waiting for linked data", color=rgba("#94A3B8"),
                       font_size=dp(10), size_hint=(1, None), height=dp(20))
            self.add_widget(msg)
            return
        row_h = dp(25)
        bar_h = dp(7)
        for name, value, color in self.items:
            pct = 100*value/total if total else 0
            row = BoxLayout(orientation="vertical", spacing=dp(2), size_hint=(1,None), height=row_h)
            lbl = Label(text=f"{name}: {value:g} ({pct:.0f}%)", color=rgba("#CBD5E1"),
                       font_size=dp(9), size_hint=(1,None), height=dp(12), halign="left", valign="middle")
            lbl.text_size=(self.width-dp(10), dp(12))
            row.add_widget(lbl)
            track = Widget(size_hint=(1,None), height=bar_h)
            with track.canvas:
                Color(*rgba("#273449")); RoundedRectangle(pos=track.pos, size=track.size, radius=[dp(4)])
                if pct > 0:
                    Color(*rgba(color)); RoundedRectangle(pos=track.pos, size=(max(dp(2), track.width*pct/100),track.height), radius=[dp(4)])
            track.bind(pos=lambda w, *_, pct=pct, color=color: self._draw_bar(w, pct, color), size=lambda w, *_, pct=pct, color=color: self._draw_bar(w, pct, color))
            row.add_widget(track)
            self.add_widget(row)
        if self.subtitle:
            sub = Label(text=self.subtitle, color=rgba("#94A3B8"), font_size=dp(8),
                        size_hint=(1,None), height=dp(12), halign="center", valign="middle")
            sub.text_size=(self.width-dp(8), dp(12))
            self.add_widget(sub)
        self.height = dp(24 + len(self.items)*25 + (12 if self.subtitle else 0) + 6)

    @staticmethod
    def _draw_bar(widget, pct, color):
        widget.canvas.clear()
        with widget.canvas:
            Color(*rgba("#273449")); RoundedRectangle(pos=widget.pos, size=widget.size, radius=[dp(4)])
            if pct > 0:
                Color(*rgba(color)); RoundedRectangle(pos=widget.pos, size=(max(dp(2), widget.width*pct/100), widget.height), radius=[dp(4)])


class SequenceMetricBar(BoxLayout):
    """A numeric, fixed-scale horizontal evidence bar; optionally split buyer/seller."""
    def __init__(self, title, mode="single", **kwargs):
        super().__init__(orientation="vertical", spacing=dp(2), size_hint_y=None, height=dp(34), **kwargs)
        self.title = title
        self.mode = mode
        self.value = None
        self.second = None
        self.caption = Label(text=title + ": —", color=rgba("#CBD5E1"), font_size=dp(9),
                             size_hint=(1, None), height=dp(13), halign="left", valign="middle")
        self.caption.bind(size=lambda w, *_: setattr(w, "text_size", w.size))
        self.add_widget(self.caption)
        self.track = Widget(size_hint=(1, None), height=dp(9))
        self.track.bind(pos=self._draw, size=self._draw)
        self.add_widget(self.track)

    def set_value(self, value, second=None, suffix=""):
        self.value, self.second = value, second
        if self.mode == "split":
            if value is None or second is None:
                self.caption.text = self.title + ": —"
            else:
                self.caption.text = "%s: BUYERS %.1f%%  |  SELLERS %.1f%%" % (self.title, value, second)
        else:
            self.caption.text = "%s: %s%s" % (self.title, "—" if value is None else ("%.1f" % value), suffix)
        self._draw()

    def _draw(self, *_):
        w = self.track
        w.canvas.clear()
        with w.canvas:
            Color(*rgba("#263244")); RoundedRectangle(pos=w.pos, size=w.size, radius=[dp(5)])
            if self.mode == "split" and self.value is not None and self.second is not None:
                total = max(0.0, float(self.value)) + max(0.0, float(self.second))
                if total > 0:
                    bw = w.width * max(0.0, float(self.value)) / total
                    Color(*rgba("#16A675")); RoundedRectangle(pos=w.pos, size=(bw, w.height), radius=[dp(5)])
                    Color(*rgba("#E05252")); RoundedRectangle(pos=(w.x+bw, w.y), size=(max(0,w.width-bw),w.height), radius=[dp(5)])
            elif self.value is not None:
                pct = max(0.0, min(100.0, float(self.value)))
                col = "#3985FF" if pct >= 60 else ("#D99A2B" if pct >= 40 else "#E05252")
                Color(*rgba(col)); RoundedRectangle(pos=w.pos, size=(max(dp(2), w.width*pct/100.0), w.height), radius=[dp(5)])


class SequenceHorizonCard(RoundedPanel):
    """Compact visual card for one 3/5/10-candle horizon."""
    def __init__(self, horizon, **kwargs):
        super().__init__(orientation="vertical", spacing=dp(4), padding=dp(7),
                         size_hint_y=None, height=dp(188), bg="#0F1724", border="#29364A", **kwargs)
        self.horizon = str(horizon)
        self.heading = Label(text=self.horizon + "-CANDLE | WAITING FOR DATA", color=rgba("#A78BFA"),
                             bold=True, font_size=dp(11), size_hint=(1,None), height=dp(18),
                             halign="left", valign="middle")
        self.heading.bind(size=lambda w, *_: setattr(w,"text_size",w.size))
        self.add_widget(self.heading)
        self.score_bar = SequenceMetricBar("Behaviour evidence score")
        self.pressure_bar = SequenceMetricBar("Buyer / seller pressure", mode="split")
        self.volume_bar = SequenceMetricBar("Relative volume", mode="single")
        self.efficiency_bar = SequenceMetricBar("Directional efficiency", mode="single")
        for bar in (self.score_bar, self.pressure_bar, self.volume_bar, self.efficiency_bar):
            self.add_widget(bar)

    def set_item(self, item):
        if not item or not item.get("available"):
            reason = (item or {}).get("reason", "WAITING FOR 1-MINUTE CANDLES")
            self.heading.text = "%s-CANDLE | %s" % (self.horizon, str(reason).replace("_", " "))
            for bar in (self.score_bar, self.pressure_bar, self.volume_bar, self.efficiency_bar):
                bar.set_value(None, None) if bar.mode == "split" else bar.set_value(None)
            return
        behaviour = str(item.get("behaviour", "UNKNOWN")).replace("_", " ")
        self.heading.text = "%s-CANDLE | %s" % (self.horizon, behaviour)
        self.score_bar.set_value(item.get("score"), suffix=" / 100")
        self.pressure_bar.set_value(item.get("buyer_pressure"), item.get("seller_pressure"))
        vr = item.get("last_volume_ratio")
        # Display volume against a fixed 2.0x scale; the numeric label retains the true ratio.
        self.volume_bar.set_value(None if vr is None else min(100.0, max(0.0, float(vr)/2.0*100.0)))
        if vr is not None:
            self.volume_bar.caption.text = "Relative volume: %.3fx  (bar scale: 0–2.0x)" % float(vr)
        eff = item.get("directional_efficiency")
        self.efficiency_bar.set_value(None if eff is None else max(0.0,min(1.0,float(eff)))*100.0,
                                      suffix=("%% (%.3f)" % float(eff)) if eff is not None else "")


class FullSessionPatternCard(RoundedPanel):
    """Compact, responsive full-session structure card with separate late-state evidence."""
    def __init__(self, **kwargs):
        super().__init__(orientation="vertical", spacing=dp(5), padding=dp(8),
                         size_hint_y=None, bg="#131823", border="#1E293B", **kwargs)
        self.bind(minimum_height=self.setter("height"))
        self.add_widget(section_header("FULL SESSION PRICE-ACTION PATTERN", THEME["orange"]))
        self.pattern_label=AutoHeightLabel(min_height=dp(36), text="Waiting for sufficient completed 1-minute candles.",
            font_size="12sp", color=rgba("#F8FAFC"), bold=True)
        self.add_widget(self.pattern_label)
        self.phase_label=AutoHeightLabel(min_height=dp(30), text="Session phases will appear after evidence capture.",
            font_size="10sp", color=rgba("#CBD5E1"))
        self.add_widget(self.phase_label)
        self.chart = SignalCandlestickChart(size_hint_y=None, height=dp(168))
        self.add_widget(self.chart)
        self.live_label=LeftLabel(text="[b]LATEST PHASE:[/b] WAITING FOR DATA", size_hint_y=None,
            height=dp(22), font_size="10sp")
        self.add_widget(self.live_label)
        bars=GridLayout(cols=2, spacing=dp(7), size_hint_y=None, height=dp(78))
        self.drawdown_bar=SequenceMetricBar("Peak-to-trough sell-off")
        self.recovery_bar=SequenceMetricBar("Recovery progress")
        self.close_bar=SequenceMetricBar("Close location in session range")
        self.late_bar=SequenceMetricBar("Late-session range share")
        for bar in (self.drawdown_bar,self.recovery_bar,self.close_bar,self.late_bar):
            bars.add_widget(bar)
        self.add_widget(bars)
        self.metrics_label=AutoHeightLabel(min_height=dp(34),
            text="O/H/L/C and session evidence will appear here.", font_size="9sp", color=rgba("#94A3B8"))
        self.add_widget(self.metrics_label)

    def set_item(self, item):
        if not item or not item.get("available"):
            self.pattern_label.text="[color=#FBBF24]%s[/color]" % escape_markup((item or {}).get("pattern","INSUFFICIENT SESSION DATA"))
            self.phase_label.text=escape_markup((item or {}).get("reason","Waiting for completed session candles."))
            self.live_label.text="[b]LATEST PHASE:[/b] WAITING FOR DATA"
            self.chart.update_chart([], {}, {})
            for bar in (self.drawdown_bar,self.recovery_bar,self.close_bar,self.late_bar): bar.set_value(None)
            self.metrics_label.text="Session metrics unavailable until valid OHLCV evidence is captured."
            return
        pattern=str(item.get("pattern","UNKNOWN")).replace("→", " > ")
        self.pattern_label.text="[b][color=#F59E0B]%s[/color][/b]" % escape_markup(pattern)
        self.phase_label.text=escape_markup(str(item.get("phases","—")).replace("→", " > "))
        # Preserve the entire session by aggregating it into <=60 OHLC buckets for legibility.
        source = list(item.get("chart_rows") or [])
        if source:
            bucket_count = min(60, len(source))
            plotted = []
            for bi in range(bucket_count):
                a = bi * len(source) // bucket_count
                b = max(a + 1, (bi + 1) * len(source) // bucket_count)
                chunk = source[a:b]
                plotted.append({"open": chunk[0]["open"], "high": max(x["high"] for x in chunk),
                    "low": min(x["low"] for x in chunk), "close": chunk[-1]["close"],
                    "volume": sum(x.get("volume", 0) or 0 for x in chunk),
                    "timestamp": chunk[0].get("timestamp", "")})
            self.chart.update_chart(plotted, {}, {})
        else:
            self.chart.update_chart([], {}, {})
        self.live_label.text="[b]LATEST PHASE:[/b] [color=#60A5FA]%s[/color]  |  [b]BIAS:[/b] %s" % (
            escape_markup(str(item.get("live_state","UNKNOWN"))), escape_markup(str(item.get("bias","UNKNOWN"))))
        self.drawdown_bar.set_value(min(100.0,max(0.0,float(item.get("selloff_pct",0) or 0)/5.0*100.0)))
        self.drawdown_bar.caption.text="Peak-to-trough sell-off: %s%% (0–5%% scale)" % item.get("selloff_pct","—")
        self.recovery_bar.set_value(min(100.0,max(0.0,float(item.get("recovery_ratio",0) or 0)/2.0*100.0)))
        self.recovery_bar.caption.text="Recovery progress: %sx (0–2.0x scale)" % item.get("recovery_ratio","—")
        self.close_bar.set_value(item.get("close_location_pct"),suffix="%")
        self.late_bar.set_value(item.get("late_range_pct"),suffix="%")
        self.metrics_label.text=("O/H/L/C: %s / %s / %s / %s   |   Net: %s%%   |   Evidence: %s/100   |   Date: %s   |   Bars: %s" % (
            item.get("open","—"),item.get("high","—"),item.get("low","—"),item.get("close","—"),
            item.get("net_return_pct","—"),item.get("evidence_score","—"),item.get("session_date","—"),item.get("count",0)))


class SignalCandlestickChart(Widget):
    """Compact 5-minute OHLC + volume chart with signal levels and time labels."""
    def __init__(self, **kwargs):
        super().__init__(**kwargs)
        self.candles = []
        self.signal = {}
        self.report = {}
        self._labels = []
        self.bind(size=self._redraw, pos=self._redraw)

    def update_chart(self, candles, signal, report):
        self.candles = list(candles or [])[-60:]
        self.signal = dict(signal or {})
        self.report = dict(report or {})
        self._redraw()

    def _clear_labels(self):
        for child in list(self.children):
            self.remove_widget(child)
        self._labels = []

    def _add_label(self, text, x, y, w, h, color="#94A3B8", size=9):
        lab = Label(text=str(text), color=rgba(color), font_size=dp(size),
                  size_hint=(None, None), size=(dp(w), dp(h)),
                  halign="center", valign="middle")
        lab.text_size = lab.size
        lab.pos = (x, y)
        self.add_widget(lab)
        self._labels.append(lab)

    def _redraw(self, *_):
        self.canvas.clear(); self._clear_labels()
        if not self.candles or self.width < dp(80) or self.height < dp(100):
            with self.canvas:
                Color(*rgba("#111827")); RoundedRectangle(pos=self.pos, size=self.size, radius=[dp(8)])
            self._add_label("CHART DATA UNAVAILABLE", self.x, self.y + self.height/2-dp(10), self.width, dp(20), "#F59E0B", 11)
            return
        rows = []
        for c in self.candles:
            try:
                o, h, l, cl = (float(c[k]) for k in ("open", "high", "low", "close"))
                if min(o, h, l, cl) <= 0 or h < max(o, cl, l) or l > min(o, cl): continue
                rows.append((c, o, h, l, cl, max(0, float(c.get("volume", 0) or 0))))
            except Exception: pass
        if not rows:
            self._add_label("INVALID CANDLE DATA", self.x, self.y+self.height/2-dp(10), self.width, dp(20), "#F59E0B", 11); return
        left, right, bottom, top = dp(46), dp(88), dp(42), dp(24)
        plot_x = self.x+left; plot_w = max(dp(20), self.width-left-right)
        label_x = plot_x+plot_w+dp(4)
        label_w = max(dp(46), right-dp(8))
        plot_y = self.y+bottom; plot_h = max(dp(50), self.height-bottom-top)
        vol_h = plot_h*0.24; price_h = plot_h-vol_h-dp(10)
        lo = min(r[3] for r in rows); hi = max(r[2] for r in rows)
        levels = []
        sig = self.signal
        for key, label, col in (("entry", "ENTRY", "#60A5FA"), ("sl", "SL", "#EF4444"), ("t1", "T1", "#22C55E"), ("t2", "T2", "#34D399")):
            v = sig.get(key)
            try: v = float(v)
            except Exception: continue
            if lo <= v <= hi: levels.append((label, v, col))
        try:
            fillv = float(self.report.get("fill_price"))
            if fillv > 0 and self.report.get("entry_triggered"): levels.append(("FILL", fillv, "#A78BFA"))
        except Exception: pass
        try:
            cmpv = float(self.report.get("cmp"))
            if cmpv > 0: levels.append(("CMP", cmpv, "#F59E0B"))
        except Exception: pass
        if levels:
            lo = min(lo, min(v for _, v, _ in levels)); hi = max(hi, max(v for _, v, _ in levels))
        span = max(hi-lo, 0.00001); lo -= span*0.06; hi += span*0.06; span = hi-lo
        xstep = plot_w/max(1, len(rows)); candle_w = max(dp(2.0), min(dp(6.5), xstep*0.72))
        vmax = max((r[5] for r in rows), default=1) or 1
        def py(v): return plot_y+vol_h+dp(8)+(v-lo)/span*price_h
        with self.canvas:
            Color(*rgba("#111827")); RoundedRectangle(pos=self.pos, size=self.size, radius=[dp(8)])
            Color(*rgba("#263244")); Line(points=[plot_x, plot_y+vol_h+dp(8), plot_x+plot_w, plot_y+vol_h+dp(8)], width=1)
            for tick in range(5):
                v = lo+span*tick/4; yy = py(v)
                Color(*rgba("#263244")); Line(points=[plot_x, yy, plot_x+plot_w, yy], width=0.6)
                self._add_label(f"{v:.2f}", self.x, yy-dp(7), left-dp(4), dp(14), "#9CA3AF", 8)
            for i, (c, o, h, l, cl, vol) in enumerate(rows):
                cx = plot_x+xstep*(i+0.5); bullish = cl >= o; col = "#10B981" if bullish else "#F87171"
                Color(*rgba(col)); Line(points=[cx, py(l), cx, py(h)], width=1.1)
                y1, y2 = py(o), py(cl); Rectangle(pos=(cx-candle_w/2, min(y1, y2)), size=(candle_w, max(dp(1.5), abs(y2-y1))))
                vh = vol/ vmax*vol_h; Rectangle(pos=(cx-candle_w/2, plot_y), size=(candle_w, max(dp(1), vh)))
            # Draw clear right-side price tags. Stagger nearby labels so ENTRY/T1/T2
            # don't collide when levels are tightly clustered.
            placed_level_labels = []
            for label, v, col in sorted(levels, key=lambda item: py(item[1])):
                yy = py(v); Color(*rgba(col)); Line(points=[plot_x, yy, plot_x+plot_w, yy], width=1.0, dash_length=dp(4), dash_offset=dp(3))
                tag_y = yy-dp(7)
                for prior_y in placed_level_labels:
                    if abs(tag_y-prior_y) < dp(15):
                        tag_y = prior_y+dp(15)
                tag_y = min(max(self.y+bottom, tag_y), self.y+self.height-top-dp(15))
                placed_level_labels.append(tag_y)
                self._add_label(f"{label} {v:.2f}", label_x, tag_y, label_w, dp(14), col, 7)
            # Signal-time marker: V3.1 compares real datetimes (the old string slice
            # never matched). Marks the latest visible candle at/before signal time.
            try:
                hh, mm = str(sig.get("signal_time", ""))[:5].split(":")
                target = int(hh) * 60 + int(mm)
                idxs = [i for i, r in enumerate(rows)
                        if isinstance(r[0].get("dt"), datetime)
                        and r[0]["dt"].hour * 60 + r[0]["dt"].minute <= target]
                if idxs:
                    xx = plot_x+xstep*(idxs[-1]+0.5); Color(*rgba("#F59E0B"))
                    Line(points=[xx, plot_y+vol_h+dp(8), xx, plot_y+vol_h+dp(8)+price_h], width=1, dash_length=dp(3))
            except Exception: pass
        self._add_label("PRICE", plot_x, self.y+self.height-dp(16), dp(42), dp(14), "#64748B", 7)
        self._add_label("VOL", plot_x, plot_y-dp(1), dp(30), dp(14), "#64748B", 7)
        if rows:
            for idx in sorted(set([0, len(rows)//2, len(rows)-1])):
                ts = rows[idx][0].get("dt") or rows[idx][0].get("timestamp") or rows[idx][0].get("time") or ""
                txt = str(ts)[11:16] if len(str(ts)) > 10 else str(ts)[:5]
                xx = plot_x+xstep*(idx+0.5)
                self._add_label(txt, xx-dp(28), self.y+dp(3), dp(56), dp(15), "#9CA3AF", 8)


# =============================================================
# FIREBASE AUTH + FIRESTORE REST CLIENT (Firebase Auth tokens are kept in memory)
# =============================================================
class FirebaseCloud:
    def __init__(self, api_key, project_id):
        self.api_key = (api_key or "").strip()
        self.project_id = (project_id or "").strip()
        self.id_token = self.refresh_token = self.uid = self.email = ""
        self.expires_at = 0.0
        self.session_persistence_error = ""

    @property
    def is_authenticated(self):
        return bool(self.id_token and self.refresh_token and self.uid)

    def _require_config(self):
        if not self.api_key or not self.project_id:
            raise RuntimeError("Firebase configuration is missing. Check source configuration or encrypted vault.")

    def _save_session(self):
        if not self.refresh_token or not self.uid:
            return
        try:
            data = json.dumps({
                "refresh_token": self.refresh_token,
                "uid": self.uid,
                "email": self.email
            }).encode("utf-8")
            cipher = _vault_key()
            nonce = os.urandom(12)
            encrypted = cipher.encrypt(nonce, data, b"SignalDoctorProFirebaseSessionV1")
            atomic_write(AUTH_SESSION_FILE, b"SDFS1" + nonce + encrypted)
            try:
                os.chmod(AUTH_SESSION_FILE, 0o600)
            except Exception:
                pass
            self.session_persistence_error = ""
        except Exception as exc:
            # Never store refresh tokens in plaintext. Allow the current Firebase
            # login to continue, but disclose that auto-login after restart is unavailable.
            self.session_persistence_error = str(exc)
            try:
                AUTH_SESSION_FILE.unlink(missing_ok=True)
            except Exception:
                pass

    def _clear_saved_session(self):
        try: AUTH_SESSION_FILE.unlink(missing_ok=True)
        except Exception: pass

    def restore_session(self):
        self._require_config()
        if not AUTH_SESSION_FILE.exists():
            return False
        try:
            raw = AUTH_SESSION_FILE.read_bytes()
            if not raw.startswith(b"SDFS1") or len(raw) < 34:
                raise ValueError("Invalid saved session")
            plain = _vault_key().decrypt(raw[5:17], raw[17:], b"SignalDoctorProFirebaseSessionV1")
            saved = json.loads(plain.decode("utf-8"))
            self.refresh_token = str(saved.get("refresh_token", ""))
            self.uid = str(saved.get("uid", ""))
            self.email = str(saved.get("email", ""))
            if not self.refresh_token or not self.uid:
                raise ValueError("Incomplete saved session")
        except Exception:
            self.logout()
            return False
        # Keep the encrypted refresh token if the device is offline. A transient
        # network error must not silently sign the user out or destroy the session.
        try:
            self.refresh_session()
        except Exception as exc:
            message = str(exc).upper()
            if "INVALID_REFRESH_TOKEN" in message or "TOKEN_EXPIRED" in message or "USER_NOT_FOUND" in message:
                self.logout()
                return False
            raise
        return self.is_authenticated

    def refresh_session(self):
        self._require_config()
        if not self.refresh_token:
            raise RuntimeError("No saved Firebase session. Please login.")
        url = f"https://securetoken.googleapis.com/v1/token?key={quote(self.api_key, safe='')}"
        r = requests.post(url, data={"grant_type":"refresh_token", "refresh_token":self.refresh_token}, timeout=20)
        data = r.json() if r.content else {}
        if not r.ok:
            raise RuntimeError("Firebase session expired/revoked: " + str(data.get("error", {}).get("message", f"HTTP {r.status_code}")))
        self.id_token = data.get("id_token", "")
        self.refresh_token = data.get("refresh_token", self.refresh_token)
        self.uid = data.get("user_id", self.uid)
        self.expires_at = _time.time() + max(60, int(data.get("expires_in", "3600")) - 60)
        if not self.id_token or not self.uid:
            raise RuntimeError("Firebase did not return a valid refreshed session.")
        self._save_session()
        return True

    def ensure_session(self):
        if not self.is_authenticated:
            raise RuntimeError("Please login to Firebase first.")
        if self.expires_at and _time.time() >= self.expires_at:
            self.refresh_session()

    def _auth_request(self, endpoint, payload):
        self._require_config()
        url = f"https://identitytoolkit.googleapis.com/v1/{endpoint}?key={quote(self.api_key, safe='')}"
        r = requests.post(url, json=payload, timeout=20)
        data = r.json() if r.content else {}
        if not r.ok:
            msg = data.get("error", {}).get("message", f"HTTP {r.status_code}")
            raise RuntimeError(str(msg).replace("EMAIL_EXISTS", "Email already registered").replace("INVALID_PASSWORD", "Invalid email/password").replace("INVALID_LOGIN_CREDENTIALS", "Invalid email/password"))
        self.id_token = data.get("idToken", "")
        self.refresh_token = data.get("refreshToken", "")
        self.uid = data.get("localId", "")
        self.email = data.get("email", self.email)
        self.expires_at = _time.time() + max(60, int(data.get("expiresIn", "3600")) - 60)
        if self.id_token and self.refresh_token and self.uid:
            self._save_session()
        return data

    def signup(self, email, password):
        return self._auth_request("accounts:signUp", {"email":email, "password":password, "returnSecureToken":True})

    def login(self, email, password):
        return self._auth_request("accounts:signInWithPassword", {"email":email, "password":password, "returnSecureToken":True})

    def reset_password(self, email):
        self._require_config()
        url = f"https://identitytoolkit.googleapis.com/v1/accounts:sendOobCode?key={quote(self.api_key, safe='')}"
        r = requests.post(url, json={"requestType":"PASSWORD_RESET", "email":email}, timeout=20)
        data = r.json() if r.content else {}
        if not r.ok: raise RuntimeError(data.get("error", {}).get("message", f"HTTP {r.status_code}"))
        return True

    def logout(self):
        self.id_token = self.refresh_token = self.uid = self.email = ""
        self.expires_at = 0.0
        self._clear_saved_session()

    def cloud_backup(self, signals, settings):
        self.ensure_session(); self._require_config()
        doc_path = f"users/{self.uid}/privateData/latest"
        url = f"https://firestore.googleapis.com/v1/projects/{quote(self.project_id, safe='')}/databases/(default)/documents/{doc_path}?updateMask.fieldPaths=payload"
        account_payload = {
            "owner_uid": self.uid,
            "signals": signals,
            "settings": {
                "risk_per_trade": settings.get("risk_per_trade", 0),
                "post_t1_policy": settings.get("post_t1_policy", "BREAKEVEN")
            }
        }
        payload = {"fields":{"payload":{"stringValue":json.dumps(account_payload,ensure_ascii=False)}}}
        r = requests.patch(url, headers={"Authorization":f"Bearer {self.id_token}","Content-Type":"application/json"}, json=payload, timeout=25)
        data = r.json() if r.content else {}
        if not r.ok: raise RuntimeError(data.get("error",{}).get("message",f"Firestore HTTP {r.status_code}"))
        return True

    def cloud_restore(self):
        self.ensure_session(); self._require_config()
        url = f"https://firestore.googleapis.com/v1/projects/{quote(self.project_id, safe='')}/databases/(default)/documents/users/{self.uid}/privateData/latest"
        r = requests.get(url, headers={"Authorization":f"Bearer {self.id_token}"}, timeout=25)
        data = r.json() if r.content else {}
        if r.status_code == 404: raise RuntimeError("No cloud backup found for this account yet.")
        if not r.ok: raise RuntimeError(data.get("error",{}).get("message",f"Firestore HTTP {r.status_code}"))
        restored = json.loads(data.get("fields",{}).get("payload",{}).get("stringValue","{}"))
        if not isinstance(restored, dict):
            raise RuntimeError("Cloud backup format is invalid.")
        owner_uid = str(restored.get("owner_uid") or "")
        if owner_uid and owner_uid != self.uid:
            raise RuntimeError("Account ownership mismatch. Restore blocked to protect private data.")
        return restored

    def admin_overview(self, endpoint=""):
        self.ensure_session()
        url = (endpoint or ADMIN_OVERVIEW_URL).strip()
        if not url.startswith("https://"): raise RuntimeError("Admin backend URL is not configured. Set ADMIN_OVERVIEW_URL in the testing build.")
        r = requests.post(url, headers={"Authorization":f"Bearer {self.id_token}","Content-Type":"application/json"}, json={}, timeout=20)
        data = r.json() if r.content else {}
        if not r.ok or not data.get("ok"): raise RuntimeError(data.get("error",f"Admin authorization failed (HTTP {r.status_code})"))
        if data.get("role") != "owner": raise RuntimeError("Owner role required")
        return data



def _load_candle_evidence():
    try:
        data = json.loads(CANDLE_TRACK_FILE.read_text(encoding="utf-8")) if CANDLE_TRACK_FILE.exists() else {}
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}

def _save_candle_evidence(data):
    tmp = CANDLE_TRACK_FILE.with_suffix(CANDLE_TRACK_FILE.suffix + ".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, default=str), encoding="utf-8")
    os.replace(tmp, CANDLE_TRACK_FILE)

def _load_json_map(path):
    try:
        value=json.loads(Path(path).read_text(encoding="utf-8")) if Path(path).exists() else {}
        return value if isinstance(value,dict) else {}
    except Exception:
        return {}

def _save_json_map(path, value):
    path=Path(path); path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_suffix(path.suffix+".tmp")
    tmp.write_text(json.dumps(value,ensure_ascii=False,default=str),encoding="utf-8")
    os.replace(tmp,path)

def _sequence_window_features(candles, window):
    """Causal OHLCV features from the last N completed candles only."""
    rows=list(candles or [])[-int(window):]
    if len(rows)<int(window):
        return {"available":False,"window":int(window),"count":len(rows),"reason":"NEED_%d_COMPLETED_CANDLES"%int(window)}
    parsed=[]
    for x in rows:
        try:
            o,h,l,c,v=(float(x[k]) for k in ("open","high","low","close","volume"))
            if min(o,h,l,c)<=0 or h<max(o,l,c) or l>min(o,c) or v<0: raise ValueError()
            parsed.append((o,h,l,c,v))
        except Exception:
            return {"available":False,"window":int(window),"count":len(rows),"reason":"INVALID_OHLCV"}
    bull=bear=0; bodies=[]; upper=[]; lower=[]; ranges=[]; volumes=[]; closes=[]
    buy_pressure=sell_pressure=0.0
    for o,h,l,c,v in parsed:
        r=max(h-l,1e-12); b=abs(c-o)/r; up=max(0,h-max(o,c))/r; lo=max(0,min(o,c)-l)/r
        bodies.append(b); upper.append(up); lower.append(lo); ranges.append(r); volumes.append(v); closes.append(c)
        if c>o: bull+=1
        elif c<o: bear+=1
        # Close-location weighted range, volume weighted but capped against outliers.
        vol_weight=min(3.0, v/(sum(volumes[:-1])/len(volumes[:-1]))) if len(volumes)>1 and sum(volumes[:-1])>0 else 1.0
        pressure=((c-l)/r-0.5)*2.0*vol_weight
        buy_pressure+=max(0.0,pressure); sell_pressure+=max(0.0,-pressure)
    first=parsed[0][0]; last=parsed[-1][3]
    net_pct=(last-first)/first*100.0 if first else 0.0
    path=sum(abs(closes[i]-closes[i-1]) for i in range(1,len(closes)))
    efficiency=abs(last-closes[0])/path if path>0 else 0.0
    avg_range=sum(ranges)/len(ranges); first_half=sum(ranges[:max(1,len(ranges)//2)])/max(1,len(ranges)//2)
    second=ranges[len(ranges)//2:]; second_half=sum(second)/len(second) if second else first_half
    compression=(second_half/first_half) if first_half>0 else None
    vol_avg=sum(volumes[:-1])/max(1,len(volumes)-1)
    volume_ratio=volumes[-1]/vol_avg if vol_avg>0 else None
    # Directional score is an evidence ranking, not a win probability.
    directional=max(-1.0,min(1.0,net_pct/max(0.05,avg_range/first*100*len(rows))))
    body_strength=sum(bodies)/len(bodies)
    buy_share=buy_pressure/(buy_pressure+sell_pressure) if buy_pressure+sell_pressure>0 else 0.5
    raw=50+35*directional+15*(buy_share-0.5)*2
    score=max(0.0,min(100.0,raw))
    label="BULLISH_PRESSURE" if score>=65 else "BEARISH_PRESSURE" if score<=35 else "BALANCED_OR_CONSOLIDATING"
    if compression is not None and compression<0.70 and abs(net_pct)<max(0.08,avg_range/first*100): label="VOLATILITY_COMPRESSION"
    if compression is not None and compression>1.35: label="VOLATILITY_EXPANSION_"+label
    return {"available":True,"window":int(window),"count":len(rows),"bull_candles":bull,"bear_candles":bear,
        "buyer_pressure":round(buy_share*100,1),"seller_pressure":round((1-buy_share)*100,1),
        "avg_body_ratio":round(body_strength*100,1),"avg_upper_wick":round(sum(upper)/len(upper)*100,1),
        "avg_lower_wick":round(sum(lower)/len(lower)*100,1),"net_return_pct":round(net_pct,4),
        "directional_efficiency":round(efficiency,3),"last_volume_ratio":round(volume_ratio,3) if volume_ratio is not None else None,
        "range_compression_ratio":round(compression,3) if compression is not None else None,
        "score":round(score,1),"behaviour":label,"is_probability":False,
        "features":{"bull_count":bull,"bear_count":bear,"buyer_pressure":round(buy_share*100,3),
            "seller_pressure":round((1-buy_share)*100,3),"avg_body_ratio":round(body_strength*100,3),
            "avg_upper_wick":round(sum(upper)/len(upper)*100,3),"avg_lower_wick":round(sum(lower)/len(lower)*100,3),
            "net_return_pct":round(net_pct,5),"directional_efficiency":round(efficiency,5),
            "last_volume_ratio":round(volume_ratio,5) if volume_ratio is not None else None,
            "range_compression_ratio":round(compression,5) if compression is not None else None}}

def build_candle_behaviour_intelligence(candles, direction="UNKNOWN"):
    """Build independent 3/5/10 completed-candle analytics plus a transparent fusion summary."""
    side=str(direction or "UNKNOWN").upper()
    side_sign=1.0 if side=="LONG" else -1.0 if side=="SHORT" else 0.0
    engines={str(n):_sequence_window_features(candles,n) for n in (3,5,10)}
    for item in engines.values():
        if item.get("available"):
            item.setdefault("features",{})["trade_side_sign"]=side_sign
    valid=[v for v in engines.values() if v.get("available")]
    if not valid:
        return {"engines":engines,"unified":{"state":"INSUFFICIENT_EVIDENCE","reason":"At least 10 completed candles are required for all horizons."}}
    scores=[v["score"] for v in valid]
    spread=max(scores)-min(scores) if len(scores)>1 else 0
    avg=sum(scores)/len(scores)
    state="BULLISH_ALIGNMENT" if avg>=62 and spread<25 else "BEARISH_ALIGNMENT" if avg<=38 and spread<25 else "HORIZON_CONFLICT" if spread>=25 else "MIXED_OR_NEUTRAL"
    return {"engines":engines,"unified":{"state":state,"average_evidence_score":round(avg,1),"score_spread":round(spread,1),
        "available_horizons":len(valid),"decision_role":"RESEARCH_EVIDENCE_ONLY_NOT_A_TRADE_INSTRUCTION"}}

def _adaptive_outcome_snapshot(signal, evidence_rows, report=None, excursion_rows=None):
    """Summarize adaptive lifecycle using 1m excursions and validator lifecycle flags."""
    report=report or {}; direction=str(signal.get("direction") or "").upper()
    entry=safe_float(signal.get("entry"),None); sl=safe_float(signal.get("sl"),None)
    lifecycle_rows=list(evidence_rows or [])
    entry_rows=[r for r in lifecycle_rows if r.get("entry_triggered")]
    if not entry_rows and not report.get("entry_triggered"):
        return {"state":"WAITING_FOR_ENTRY","mfe_r":None,"mae_r":None,"realised_r":None}
    first_entry=entry_rows[0] if entry_rows else {}
    fill=safe_float(first_entry.get("fill_price"),safe_float(report.get("fill_price"),entry))
    if direction not in ("LONG","SHORT") or fill is None or sl is None or fill==sl:
        return {"state":"OUTCOME_NOT_AVAILABLE","mfe_r":None,"mae_r":None,"realised_r":None}
    risk=abs(fill-sl); rows=list(excursion_rows or lifecycle_rows)
    entry_ts=str(first_entry.get("entry_trigger_time") or first_entry.get("timestamp") or report.get("entry_trigger_time") or "")
    try:
        entry_dt=parse_iso_timestamp(entry_ts)
        entry_dt=entry_dt.replace(tzinfo=IST) if entry_dt.tzinfo is None else entry_dt.astimezone(IST)
    except Exception:
        entry_dt=None
    after=[]
    for row in rows:
        try:
            row_dt=parse_iso_timestamp(row.get("timestamp") or row.get("dt") or "")
            row_dt=row_dt.replace(tzinfo=IST) if row_dt.tzinfo is None else row_dt.astimezone(IST)
            if entry_dt is None or row_dt>=entry_dt: after.append(row)
        except Exception:
            continue
    if not after: return {"state":"ENTRY_TRIGGERED_WAITING_FOR_POST_ENTRY_EVIDENCE","mfe_r":None,"mae_r":None,"realised_r":None}
    highs=[safe_float(r.get("high"),None) for r in after]; lows=[safe_float(r.get("low"),None) for r in after]
    highs=[x for x in highs if x is not None]; lows=[x for x in lows if x is not None]
    if not highs or not lows: return {"state":"INSUFFICIENT_OHLC","mfe_r":None,"mae_r":None,"realised_r":None}
    if direction=="LONG": mfe=(max(highs)-fill)/risk; mae=(fill-min(lows))/risk
    else: mfe=(fill-min(lows))/risk; mae=(max(highs)-fill)/risk
    terminal="AMBIGUOUS" if report.get("ambiguous_sequence") else "T2" if report.get("t2_hit") else "T1" if report.get("t1_hit") else "SL" if report.get("sl_hit") else "SESSION_END_PENDING_AUDIT" if not signal.get("is_finalized") else "SESSION_END"
    realised=safe_float(report.get("realised_r",report.get("realized_r",signal.get("realised_r",signal.get("realized_r")))),None)
    return {"state":terminal,"mfe_r":round(max(0,mfe),3),"mae_r":round(max(0,mae),3),"realised_r":realised,
        "entry_price":fill,"initial_risk_points":risk,"evidence_candles_after_entry":len(after),
        "note":"MFE/MAE from observed OHLC range; intrabar event ordering remains ambiguous where multiple levels occur in one candle."}

def build_candle_lifecycle(signal, candles):
    """Build tracker rows by replaying the authoritative CandleValidator.
    Every row is a cumulative replay through that candle, so TRACK cannot
    disagree with the validator's entry/SL/T1/T2/ambiguity decisions.
    """
    try:
        signal_dt = parse_signal_datetime(signal)
    except Exception:
        signal_dt = None
    ordered=[]
    for c in sorted(candles or [], key=lambda x: x.get("dt") or datetime.min.replace(tzinfo=IST)):
        dt=c.get("dt")
        if not isinstance(dt, datetime):
            continue
        dt=dt.replace(tzinfo=IST) if dt.tzinfo is None else dt.astimezone(IST)
        if signal_dt and dt < signal_dt:
            continue
        ordered.append(dict(c,dt=dt))
    rows=[]
    validator=CandleValidator("BREAKEVEN")
    for idx,c in enumerate(ordered):
        prefix=ordered[:idx+1]
        try:
            result=validator.validate(signal,prefix,ltp=c.get("close"))
            status=result.get("status","")
            verdict=result.get("verdict","")
            # Keep only validator-confirmed lifecycle flags. Missing T2 is not a hit.
            flags={
                "entry_triggered":bool(result.get("entry_triggered")),
                "t1_hit":bool(result.get("t1_hit")),
                "t2_hit":bool(result.get("t2_hit")) if signal.get("t2") is not None else False,
                "sl_hit":bool(result.get("sl_hit")),
                "ambiguous":bool(result.get("ambiguous_sequence")),
                "verdict":verdict,"status":status,
                "fill_price":result.get("fill_price",0),
                "entry_trigger_time":result.get("entry_trigger_time",""),
                "t1_hit_time":result.get("t1_hit_time",""),
                "t2_hit_time":result.get("t2_hit_time",""),
                "sl_hit_time":result.get("sl_hit_time",""),
            }
        except Exception as exc:
            flags={"entry_triggered":False,"t1_hit":False,"t2_hit":False,
                   "sl_hit":False,"ambiguous":False,"verdict":"EVIDENCE INSUFFICIENT",
                   "status":str(exc),"fill_price":0,"entry_trigger_time":"",
                   "t1_hit_time":"","t2_hit_time":"","sl_hit_time":""}
        o,h,l,cl,vol=(safe_float(c.get(k),0) for k in ("open","high","low","close","volume"))
        rng=max(h-l,1e-12)
        body=abs(cl-o)/rng
        close_pos=(cl-l)/rng
        rows.append({"timestamp":c.get("timestamp",c["dt"].isoformat()),"dt":c["dt"].isoformat(),
            "open":o,"high":h,"low":l,"close":cl,"volume":vol,
            "candle":"BULLISH" if cl>o else "BEARISH" if cl<o else "DOJI",
            "momentum":None,"volume_ratio":None,"ema9_sma":0,"ema20_sma":0,
            "above_ema9":False,"above_ema20":False,
            "entry_crossed":flags["entry_triggered"],**flags,
            "body_pct":round(body*100,2),"close_position_pct":round(close_pos*100,2),
            "evidence_quality":c.get("evidence_quality","COMPLETE" if c.get("is_complete",True) else "PARTIAL_1M_EVIDENCE")})
    return rows



def audit_evidence_coverage(signal, evidence_rows, accept_partial=False):
    """Require every expected completed 5m slot through the session close.

    accept_partial is used only for authoritative end-of-day historical data, where an
    absent 1m minute normally means no trades printed (thin stocks), not a feed hole.
    Limitation: assumes the regular 09:15-15:30 session (75 slots); early-close and
    special sessions will not reach full coverage."""
    try:
        signal_dt = parse_signal_datetime(signal)
        day = signal_dt.date()
        start_min = 555
        sig_min = signal_dt.hour * 60 + signal_dt.minute
        first_bucket = max(0, (sig_min - start_min + 4) // 5)
        expected = []
        for bucket in range(first_bucket, 75):
            minute = start_min + bucket * 5
            expected.append(datetime.combine(day, datetime.min.time()).replace(
                hour=minute // 60, minute=minute % 60, tzinfo=IST))
        got = {}
        for row in evidence_rows or []:
            dt = parse_iso_timestamp(row.get("timestamp") or row.get("dt", ""))
            dt = dt.replace(tzinfo=IST) if dt.tzinfo is None else dt.astimezone(IST)
            got[dt] = row
        missing = [dt for dt in expected if dt not in got]
        partial = [dt for dt in expected if dt in got
                   and got[dt].get("evidence_quality") not in (None, "COMPLETE")]
        return {"complete": not missing and (accept_partial or not partial),
                "missing": len(missing), "partial": len(partial), "expected": len(expected),
                "last_expected": expected[-1].isoformat() if expected else ""}
    except Exception as exc:
        return {"complete": False, "reason": str(exc)}


def _rows_to_candles(rows):
    out = []
    for row in rows or []:
        try:
            dt = parse_iso_timestamp(row.get("timestamp") or row.get("dt", ""))
            out.append({"timestamp": row.get("timestamp", dt.isoformat()), "dt": dt,
                        **{k: safe_float(row.get(k), 0.0) for k in ("open", "high", "low", "close", "volume")}})
        except Exception:
            continue
    return out


def finalize_audited_signal(signal, candles, policy="BREAKEVEN"):
    """Replay full-session evidence and freeze the signal.

    Only real, candle-proven outcomes are recorded as outcomes. Heuristic live verdicts
    (HOLD / EXIT WARNING / EXIT - BREAKOUT FAILED) are never frozen: a trade that reached
    neither stop nor target is recorded as a session-end state with no R value."""
    lifecycle_defaults(signal)
    if signal.get("is_finalized"):
        return {"ok": True, "already_finalized": True, "report": signal.get("final_report", {})}
    if signal.get("audit_state") != "AUDIT_PENDING":
        return {"ok": False, "reason": "Signal must enter AUDIT_PENDING before finalization"}
    if not candles:
        return {"ok": False, "reason": "No full-session candle evidence; keep AUDIT_PENDING"}
    try:
        report = CandleValidator(policy).validate(signal, candles, ltp=None)
    except Exception as exc:
        return {"ok": False, "reason": "Audit replay failed: " + str(exc)}
    verdict_u = str(report.get("verdict", "")).upper()
    if report.get("ambiguous_sequence"):
        audit_status = "FINALIZED_AMBIGUOUS"
    elif not report.get("entry_triggered") and "INVALIDATED" in verdict_u:
        audit_status = "FINALIZED_SETUP_INVALIDATED"
    elif is_final_verdict(report.get("verdict", ""), signal.get("t2")):
        audit_status = "FINALIZED_OUTCOME"
    else:
        audit_status = "FINALIZED_SESSION_END"
        if not report.get("entry_triggered"):
            report["verdict"], report["status"] = "EXPIRED — NO ENTRY", "SESSION ENDED WITHOUT ENTRY"
            audit_status = "FINALIZED_NO_ENTRY"
        elif report.get("t1_hit"):
            report["verdict"] = "T1 HIT — T2 NOT REACHED (SESSION END)"
            report["status"] = "T1 REACHED; NO FURTHER TARGET OR STOP BEFORE CLOSE"
        else:
            report["verdict"] = "SESSION END — POSITION UNRESOLVED"
            report["status"] = "ENTRY TRIGGERED; NEITHER TARGET NOR STOP REACHED"
        # Preserve an evidence-confirmed T1 conversion. A session-end audit may
        # leave T2 unresolved, but must never erase the already observed T1 event.
        if report.get("t1_hit"):
            report["live_score"] = 95.0  # lifecycle display score; NOT setup quality or probability
            report["live_t1_chance"] = None  # T1 is already HIT; no forward estimate applies
            report["live_t2_chance"] = None if signal.get("t2") is not None else None
            report["live_sl_risk"] = None  # post-T1 stop outcome depends on policy and later evidence
            report.setdefault("reasons", []).append(
                "T1 was confirmed by candle replay; T2/stop outcome remains unresolved at session end")
        else:
            report["live_score"] = report["live_t1_chance"] = None
            report["live_t2_chance"] = report["live_sl_risk"] = None
            report.setdefault("reasons", []).append(
                "Session ended: no heuristic live verdict is recorded as an outcome")
    frozen = dict(report)
    frozen["audit_status"] = audit_status
    frozen["audited_at"] = now_text()
    frozen["post_t1_policy"] = policy
    frozen["ltp_available"] = False
    signal["final_report"] = frozen
    signal["final_outcome"] = str(frozen.get("verdict", ""))
    signal["audit_state"] = audit_status
    signal["is_finalized"] = True
    signal["finalized_at"] = now_text()
    lifecycle_event(signal, "AUDIT_FINALIZED", {"audit_status": audit_status, "verdict": frozen.get("verdict", "")})
    return {"ok": True, "already_finalized": False, "report": frozen}


def run_signal_audit(signal, stored_rows, policy="BREAKEVEN", fetch_historical=None):
    """One audit attempt. Uses stored evidence if it covers the whole session; otherwise
    re-fetches the day's historical 1m data (if a fetcher is supplied) so a stale or
    interrupted capture can never leave a signal stranded in AUDIT_PENDING."""
    coverage = (audit_evidence_coverage(signal, stored_rows) if stored_rows
                else {"complete": False, "reason": "No stored candle evidence"})
    candles, source, new_rows = None, "STORED_EVIDENCE", None
    if coverage.get("complete"):
        candles = _rows_to_candles(stored_rows)
    elif fetch_historical is not None:
        try:
            fetched = fetch_historical(signal)
        except Exception as exc:
            return {"ok": False, "reason": "Historical refetch failed: " + friendly_error(exc)}
        new_rows = build_candle_lifecycle(signal, fetched)
        coverage = audit_evidence_coverage(signal, new_rows, accept_partial=True)
        if coverage.get("complete"):
            candles, source = fetched, "HISTORICAL_REFETCH"
            signal["audit_partial_bars"] = coverage.get("partial", 0)
    if not candles:
        return {"ok": False, "reason": f"Evidence coverage incomplete: {coverage}", "new_rows": new_rows}
    result = finalize_audited_signal(signal, candles, policy)
    result["source"], result["new_rows"] = source, new_rows
    if result.get("ok") and not result.get("already_finalized"):
        signal["audit_data_source"] = source
    return result


# ============================================================
# V5.4 — ML BEHAVIOUR INTELLIGENCE (LEAKAGE-SAFE FOUNDATION)
# ============================================================
ML_FEATURE_COLUMNS = (
    "body_pct", "upper_wick_pct", "lower_wick_pct", "close_position_pct",
    "momentum_pct", "momentum_acceleration_pct", "volume_ratio20",
    "ema9_slope_pct", "ema20_slope_pct", "close_vs_ema9_pct",
    "close_vs_ema20_pct", "consecutive_bullish", "consecutive_bearish", "atr14_pct",
)
ML_FORBIDDEN_FEATURES = {
    "entry_triggered_asof", "t1_hit_asof", "t2_hit_asof", "sl_hit_asof",
    "ambiguous_asof", "fill_price_asof", "final_outcome_label",
    "label_status", "finalized_at", "timestamp", "signal_date", "signal_time",
    "signal_id", "symbol", "direction", "entry", "stop_loss", "target1", "target2",
}
ML_MODEL_FILE = BASE_DIR / "signal_doctor_ml_behaviour.pkl"
ML_DATASET_FILE = BASE_DIR / "signal_doctor_ml_candle_training.csv"

def ml_resolve_dataset_path(user_path=""):
    """Resolve the training CSV across app-private and common Android shared folders."""
    filename = "signal_doctor_ml_candle_training.csv"
    raw = str(user_path or "").strip().strip('"').strip("'")
    candidates = []
    if raw:
        candidates.append(Path(raw).expanduser())
    candidates.extend([
        BASE_DIR / filename,
        Path("/storage/emulated/0/Download") / filename,
        Path("/storage/emulated/0/Documents") / filename,
        Path("/storage/emulated/0") / filename,
        Path("/sdcard/Download") / filename,
        Path("/sdcard/Documents") / filename,
        Path.home() / "storage" / "shared" / "Download" / filename,
    ])
    seen = set()
    for candidate in candidates:
        try:
            key = str(candidate)
            if key in seen:
                continue
            seen.add(key)
            if candidate.is_file() and candidate.stat().st_size > 0:
                return candidate.resolve()
        except (OSError, RuntimeError):
            continue
    return None

def ml_candle_behaviour(row, direction="LONG"):
    """Direction-normalized evidence score; heuristic only, never a win probability."""
    d = str(direction or "LONG").upper()
    if d not in ("LONG", "SHORT"):
        d = "LONG"
    def val(k):
        return _num((row or {}).get(k))
    body = val("body_pct")
    close_pos = val("close_position_pct")
    momentum = val("momentum_pct")
    accel = val("momentum_acceleration_pct")
    vol = val("volume_ratio20")
    ema9 = val("ema9_slope_pct")
    ema20 = val("ema20_slope_pct")
    upper = val("upper_wick_pct")
    lower = val("lower_wick_pct")
    aligned_close = close_pos if d == "LONG" else (100.0-close_pos if close_pos is not None else None)
    adverse_wick = upper if d == "LONG" else lower
    aligned_mom = momentum if d == "LONG" else (-momentum if momentum is not None else None)
    aligned_accel = accel if d == "LONG" else (-accel if accel is not None else None)
    aligned_ema9 = ema9 if d == "LONG" else (-ema9 if ema9 is not None else None)
    aligned_ema20 = ema20 if d == "LONG" else (-ema20 if ema20 is not None else None)
    parts, weights = [], []
    if body is not None:
        parts.append(min(1.0, max(0.0, body/65.0)) * 20.0 * (1 if aligned_close is None or aligned_close >= 50 else -1)); weights.append(20)
    if aligned_close is not None:
        parts.append(((aligned_close-50.0)/50.0)*20.0); weights.append(20)
    if adverse_wick is not None:
        parts.append((1.0-min(1.0,max(0.0,adverse_wick/60.0)))*10.0); weights.append(10)
    if aligned_mom is not None:
        parts.append(max(-1.0,min(1.0,aligned_mom/0.5))*15.0); weights.append(15)
    if aligned_accel is not None:
        parts.append(max(-1.0,min(1.0,aligned_accel/0.2))*10.0); weights.append(10)
    if vol is not None:
        parts.append(max(-1.0,min(1.0,(vol-1.0)/1.5))*10.0); weights.append(10)
    if aligned_ema9 is not None:
        parts.append(max(-1.0,min(1.0,aligned_ema9/0.3))*7.5); weights.append(7.5)
    if aligned_ema20 is not None:
        parts.append(max(-1.0,min(1.0,aligned_ema20/0.3))*7.5); weights.append(7.5)
    coverage = sum(weights)
    if not coverage:
        return {"score": None, "coverage_pct": 0, "behaviour": "INSUFFICIENT_EVIDENCE", "direction": d, "is_probability": False}
    # Re-center the weighted evidence so missing features do not act as bearish evidence.
    score = max(0.0, min(100.0, 50.0 + (sum(parts)/coverage)*50.0))
    if coverage < 35:
        label = "INSUFFICIENT_EVIDENCE"
    elif score >= 70:
        label = "DIRECTIONAL_CONTINUATION_EVIDENCE"
    elif score >= 57:
        label = "SUPPORTIVE_EVIDENCE"
    elif score <= 30:
        label = "ADVERSE_DIRECTIONAL_EVIDENCE"
    elif score <= 43:
        label = "WEAKENING_EVIDENCE"
    else:
        label = "MIXED_OR_NEUTRAL_EVIDENCE"
    return {"score": round(score, 1), "coverage_pct": round(coverage, 1), "behaviour": label, "direction": d, "is_probability": False, "note": "Evidence ranking only; not a prediction or trade instruction"}

def ml_predict_outcome(features, model_path=None):
    """Return a research-only model class, never a trade instruction or calibrated probability."""
    path = Path(model_path or ML_MODEL_FILE)
    if not path.exists():
        return {"available": False, "predicted_class": None, "reason": "NO_TRAINED_MODEL"}
    try:
        import pickle
        import numpy as np
        with path.open("rb") as fh:
            payload = pickle.load(fh)
        columns = payload.get("features", [])
        model = payload.get("model")
        if not model or tuple(columns) != tuple(ML_FEATURE_COLUMNS):
            return {"available": False, "predicted_class": None, "reason": "MODEL_SCHEMA_MISMATCH"}
        vector = [_num((features or {}).get(k)) for k in columns]
        if not any(v is not None for v in vector):
            return {"available": False, "predicted_class": None, "reason": "NO_FEATURE_EVIDENCE"}
        x = np.asarray([[np.nan if v is None else float(v) for v in vector]], dtype=float)
        label = str(model.predict(x)[0])
        return {"available": True, "predicted_class": label, "reason": "RESEARCH_ONLY_NOT_A_TRADE_DECISION", "trained_at": payload.get("trained_at"), "test_balanced_accuracy": payload.get("test_balanced_accuracy")}
    except Exception as exc:
        return {"available": False, "predicted_class": None, "reason": "MODEL_INFERENCE_FAILED: " + str(exc)}


def ml_build_candle_feature_rows(signal, evidence_rows):
    """Build causal, per-candle features using only the candle and earlier candles."""
    import math
    rows = []
    closes, volumes, trs = [], [], []
    ema9 = ema20 = ema50 = None
    prev_close = None
    alpha9, alpha20, alpha50 = 2/10, 2/21, 2/51
    previous_momentum = None
    for raw in sorted(evidence_rows or [], key=lambda x: str(x.get("timestamp", ""))):
        try:
            o,h,l,c = (float(raw[k]) for k in ("open","high","low","close"))
            v = max(0.0, float(raw.get("volume") or 0))
            if min(o,h,l,c) <= 0 or h < max(o,l,c) or l > min(o,c):
                continue
        except Exception:
            continue
        rng=max(h-l, 1e-12); body=abs(c-o)/rng*100
        upper=max(0.0,h-max(o,c))/rng*100
        lower=max(0.0,min(o,c)-l)/rng*100
        close_pos=(c-l)/rng*100
        momentum=((c-prev_close)/prev_close*100) if prev_close else None
        accel=(momentum-previous_momentum) if momentum is not None and previous_momentum is not None else None
        ema9=c if ema9 is None else alpha9*c+(1-alpha9)*ema9
        ema20=c if ema20 is None else alpha20*c+(1-alpha20)*ema20
        ema50=c if ema50 is None else alpha50*c+(1-alpha50)*ema50
        volume_sma=(sum(volumes[-20:])/len(volumes[-20:])) if volumes else None
        vol_ratio=(v/volume_sma) if volume_sma and volume_sma>0 else None
        tr=max(h-l, abs(h-prev_close), abs(l-prev_close)) if prev_close is not None else h-l
        trs.append(tr)
        atr=(sum(trs[-14:])/len(trs[-14:])) if trs else None
        def pct_delta(a,b): return ((a-b)/b*100) if b not in (None,0) else None
        rows.append({
            "dataset_version":"1.0", "timeframe":"5M_TRACKED", "signal_id":str(signal.get("signal_id") or signal.get("id") or ""),
            "symbol":str(signal.get("stock") or ""), "direction":str(signal.get("direction") or "LONG").upper(),
            "signal_date":str(signal.get("signal_date") or ""), "signal_time":str(signal.get("signal_time") or ""),
            "timestamp":str(raw.get("timestamp") or raw.get("dt") or ""),
            "open":o,"high":h,"low":l,"close":c,"volume":v,
            "body_pct":body,"upper_wick_pct":upper,"lower_wick_pct":lower,"close_position_pct":close_pos,
            "momentum_pct":momentum,"momentum_acceleration_pct":accel,"volume_ratio20":vol_ratio,
            "ema9_slope_pct":pct_delta(ema9, rows[-1].get("ema9") if rows else None),
            "ema20_slope_pct":pct_delta(ema20, rows[-1].get("ema20") if rows else None),
            "close_vs_ema9_pct":pct_delta(c,ema9),"close_vs_ema20_pct":pct_delta(c,ema20),
            "consecutive_bullish":(int(rows[-1].get("consecutive_bullish",0))+1 if c>o and rows else (1 if c>o else 0)),
            "consecutive_bearish":(int(rows[-1].get("consecutive_bearish",0))+1 if c<o and rows else (1 if c<o else 0)),
            "atr14_pct":(atr/c*100) if atr is not None and c else None,
            "ema9":ema9,"ema20":ema20,"ema50":ema50,
            "entry":signal.get("entry"),"stop_loss":signal.get("sl"),"target1":signal.get("t1"),"target2":signal.get("t2"),
            "entry_triggered_asof":int(bool(raw.get("entry_triggered"))),
            "t1_hit_asof":int(bool(raw.get("t1_hit"))),"t2_hit_asof":int(bool(raw.get("t2_hit"))),
            "sl_hit_asof":int(bool(raw.get("sl_hit"))),"ambiguous_asof":int(bool(raw.get("ambiguous"))),
            "fill_price_asof":raw.get("fill_price"),"evidence_quality":raw.get("evidence_quality","COMPLETE"),
            "final_outcome_label":"","label_status":"PENDING_AUDIT","finalized_at":""
        })
        closes.append(c); volumes.append(v)
        previous_momentum=momentum; prev_close=c
    return rows


def ml_upsert_audited_signal(csv_path, signal, evidence_rows, final_report):
    """Attach an audited outcome to one signal's causal candle rows; skip non-trade outcomes."""
    import csv as _csv
    report=final_report or {}
    if report.get("ambiguous_sequence"):
        return {"added":0,"eligible":False,"reason":"Ambiguous chronology is excluded from supervised outcome training"}
    if not report.get("entry_triggered"):
        return {"added":0,"eligible":False,"reason":"No executed entry; not a trade-outcome training sample"}
    if report.get("t2_hit"):
        label="T2_HIT"
    elif report.get("t1_hit"):
        label="T1_HIT"
    elif report.get("sl_hit"):
        label="SL_HIT"
    else:
        return {"added":0,"eligible":False,"reason":"No decisive target/stop outcome; retain as audit history, not supervised label"}
    path=Path(csv_path); path.parent.mkdir(parents=True,exist_ok=True)
    generated=ml_build_candle_feature_rows(signal,evidence_rows)
    if not generated:
        return {"added":0,"eligible":False,"reason":"No valid candle feature rows available"}
    exists=path.exists() and path.stat().st_size>0
    existing=[]; fieldnames=[]
    if exists:
        with path.open("r",newline="",encoding="utf-8-sig") as fh:
            reader=_csv.DictReader(fh); fieldnames=list(reader.fieldnames or []); existing=list(reader)
    if not fieldnames:
        fieldnames=list(generated[0].keys())
    sid=str(signal.get("signal_id") or signal.get("id") or "")
    matching=[r for r in existing if str(r.get("signal_id") or "")==sid]
    now=now_text()
    if matching:
        for r in existing:
            if str(r.get("signal_id") or "")==sid:
                r["final_outcome_label"]=label; r["label_status"]="AUDITED_FINAL"; r["finalized_at"]=now
        added=0
    else:
        for r in generated:
            r["final_outcome_label"]=label; r["label_status"]="AUDITED_FINAL"; r["finalized_at"]=now
        existing.extend(generated); added=len(generated)
    tmp=path.with_suffix(path.suffix+".tmp")
    with tmp.open("w",newline="",encoding="utf-8") as fh:
        writer=_csv.DictWriter(fh,fieldnames=fieldnames,extrasaction="ignore"); writer.writeheader()
        for r in existing: writer.writerow({k:r.get(k,"") for k in fieldnames})
    os.replace(tmp,path)
    return {"added":added,"eligible":True,"label":label,"signal_id":sid,"rows":len(generated)}


def ml_audit_dataset(csv_path):
    """Audit dataset and label sufficiency without training on incomplete outcomes."""
    import csv as _csv
    path = Path(csv_path)
    if not path.exists():
        return {"ok": False, "reason": "Dataset not found: " + str(path)}
    try:
        with path.open("r", newline="", encoding="utf-8-sig") as fh:
            rows = list(_csv.DictReader(fh))
    except Exception as exc:
        return {"ok": False, "reason": "CSV read failed: " + str(exc)}
    signals = {}
    labels_by_signal = {}
    pending = audited = 0
    for row in rows:
        sid = str(row.get("signal_id") or "").strip()
        if sid:
            signals.setdefault(sid, row)
        status = str(row.get("label_status") or "").upper()
        label = str(row.get("final_outcome_label") or "").strip().upper()
        if status == "AUDITED_FINAL" and label:
            audited += 1
            if sid:
                labels_by_signal.setdefault(sid, set()).add(label)
        else:
            pending += 1
    clean_labels = {sid: next(iter(labels)) for sid, labels in labels_by_signal.items() if len(labels) == 1}
    inconsistent = [sid for sid, labels in labels_by_signal.items() if len(labels) != 1]
    class_counts = {}
    for label in clean_labels.values():
        class_counts[label] = class_counts.get(label, 0) + 1
    directions = {}
    for row in signals.values():
        d = str(row.get("direction") or "UNKNOWN").upper(); directions[d] = directions.get(d, 0) + 1
    eligible = len(clean_labels) >= 20 and len(class_counts) >= 2 and min(class_counts.values() or [0]) >= 5 and not inconsistent
    return {"ok": True, "rows": len(rows), "signals": len(signals), "audited_rows": audited, "pending_rows": pending, "audited_signals": len(clean_labels), "class_counts": class_counts, "directions": directions, "inconsistent_signal_labels": len(inconsistent), "train_eligible": eligible, "reason": "Sufficient audited independent signals and classes" if eligible else "Training blocked: need >=20 audited signals, >=2 outcome classes, >=5 signals per class, and consistent labels per signal"}

def ml_train_dataset(csv_path, model_path=None):
    """Group-split by signal_id; no lifecycle/outcome fields enter model features."""
    audit = ml_audit_dataset(csv_path)
    if not audit.get("ok"):
        return audit
    if not audit.get("train_eligible"):
        return {**audit, "trained": False, "reason": audit.get("reason")}
    try:
        import csv as _csv, pickle
        import numpy as np
        from sklearn.ensemble import RandomForestClassifier
        from sklearn.impute import SimpleImputer
        from sklearn.pipeline import Pipeline
        from sklearn.metrics import balanced_accuracy_score
        with Path(csv_path).open("r", newline="", encoding="utf-8-sig") as fh:
            rows = list(_csv.DictReader(fh))
        X, y, groups, group_dates = [], [], [], {}
        labels_by_signal = {}
        for r in rows:
            sid = str(r.get("signal_id") or "").strip()
            label = str(r.get("final_outcome_label") or "").strip().upper()
            if str(r.get("label_status") or "").upper() != "AUDITED_FINAL" or not sid or not label:
                continue
            labels_by_signal.setdefault(sid, set()).add(label)
            date_text = str(r.get("signal_date") or r.get("finalized_at") or "")
            if date_text:
                group_dates[sid] = min(group_dates.get(sid, date_text), date_text)
        valid = {sid: next(iter(v)) for sid, v in labels_by_signal.items() if len(v) == 1}
        for r in rows:
            sid = str(r.get("signal_id") or "").strip()
            if sid not in valid or str(r.get("label_status") or "").upper() != "AUDITED_FINAL":
                continue
            vals = []
            for k in ML_FEATURE_COLUMNS:
                n = _num(r.get(k)); vals.append(float(n) if n is not None else np.nan)
            X.append(vals); y.append(valid[sid]); groups.append(sid)
        X, y, groups = np.asarray(X, dtype=float), np.asarray(y), np.asarray(groups)
        # Chronological holdout at signal level: every candle from one signal stays
        # on one side of the boundary. No random row split and no signal leakage.
        ordered_groups = sorted(set(groups), key=lambda sid: (group_dates.get(sid, "9999"), sid))
        cut = max(1, min(len(ordered_groups)-1, int(len(ordered_groups) * 0.75)))
        train_groups, test_groups = set(ordered_groups[:cut]), set(ordered_groups[cut:])
        train_idx = np.asarray([i for i, sid in enumerate(groups) if sid in train_groups], dtype=int)
        test_idx = np.asarray([i for i, sid in enumerate(groups) if sid in test_groups], dtype=int)
        if len(set(y[train_idx])) < 2 or len(set(y[test_idx])) < 2:
            return {**audit, "trained": False, "reason": "Chronological holdout does not contain every outcome class in both train and test periods; collect more dated audited signals"}
        model = Pipeline([("imputer", SimpleImputer(strategy="median", add_indicator=True)), ("classifier", RandomForestClassifier(n_estimators=300, min_samples_leaf=3, class_weight="balanced_subsample", random_state=42, n_jobs=-1))])
        model.fit(X[train_idx], y[train_idx])
        score = float(balanced_accuracy_score(y[test_idx], model.predict(X[test_idx])))
        out = Path(model_path or ML_MODEL_FILE)
        tmp = out.with_suffix(out.suffix + ".tmp")
        with tmp.open("wb") as fh:
            pickle.dump({"model": model, "features": list(ML_FEATURE_COLUMNS), "trained_at": now_text(), "group_split": True, "chronological_holdout": True, "test_balanced_accuracy": score, "training_signals": sorted(set(groups[train_idx]))}, fh, protocol=pickle.HIGHEST_PROTOCOL)
        os.replace(tmp, out)
        return {**audit, "trained": True, "model_path": str(out), "test_balanced_accuracy": round(score, 4), "training_signal_count": len(set(groups[train_idx])), "test_signal_count": len(set(groups[test_idx]))}
    except ImportError as exc:
        return {**audit, "trained": False, "reason": "scikit-learn/numpy unavailable: " + str(exc)}
    except Exception as exc:
        return {**audit, "trained": False, "reason": "Training failed safely: " + str(exc)}




SEQUENCE_FEATURE_KEYS = (
    "buyer_pressure","seller_pressure","avg_body_ratio","avg_upper_wick","avg_lower_wick",
    "net_return_pct","directional_efficiency","last_volume_ratio","range_compression_ratio",
    "bull_count","bear_count","trade_side_sign")
SEQUENCE_MODEL_FILES = {"3":SEQUENCE_MODEL_DIR/"model_3.pkl","5":SEQUENCE_MODEL_DIR/"model_5.pkl",
                       "10":SEQUENCE_MODEL_DIR/"model_10.pkl","unified":SEQUENCE_MODEL_DIR/"model_unified.pkl"}

def _sequence_features_at_signal(signal, one_min_rows):
    """Take only completed 1m bars available at signal timestamp (causal snapshot)."""
    try: cutoff=parse_signal_datetime(signal)
    except Exception: cutoff=None
    eligible=[]
    for row in one_min_rows or []:
        try:
            dt=parse_iso_timestamp(row.get("timestamp") or row.get("dt") or "")
            # Upstox 1m candle timestamps denote interval start; only include bars
            # whose full one-minute interval ended no later than the signal time.
            if cutoff is not None and dt+timedelta(minutes=1)>cutoff: continue
            eligible.append(dict(row))
        except Exception: continue
    eligible.sort(key=lambda x:str(x.get("timestamp") or x.get("dt") or ""))
    side=str(signal.get("direction") or "").upper()
    side_sign=1.0 if side=="LONG" else -1.0 if side=="SHORT" else 0.0
    result={n:_sequence_window_features(eligible,n) for n in (3,5,10)}
    for item in result.values():
        if item.get("available"):
            item.setdefault("features",{})["trade_side_sign"]=side_sign
    return result

def _sequence_outcome_label(report):
    r=report or {}
    if r.get("ambiguous_sequence"): return None
    def event_time(key):
        value=str(r.get(key) or "").strip()
        return value if value else None
    t1,t2,sl=event_time("t1_hit_time"),event_time("t2_hit_time"),event_time("sl_hit_time")
    # A later SL after T1 is not mislabeled as a T1 win. T2/SL chronology
    # must be explicit; same/unknown-candle ordering is not guessed.
    if r.get("t2_hit") and r.get("sl_hit"):
        if not t2 or not sl or t2==sl: return None
        return "T2_HIT" if t2<sl else ("SL_AFTER_T1" if r.get("t1_hit") and t1 and t1<sl else "SL_HIT")
    if r.get("sl_hit"):
        if r.get("t1_hit") and t1 and sl and t1<sl: return "SL_AFTER_T1"
        return "SL_HIT"
    if r.get("t2_hit"): return "T2_HIT"
    # T1 touch alone is not a realised trade outcome when T2/stop/exit is unresolved.
    # Session-end samples are retained only when the audited report supplies a
    # valid realised R; otherwise no supervised outcome label is invented.
    rr=safe_float(r.get("realised_r",r.get("realized_r")),None)
    if rr is not None: return "SESSION_END_POSITIVE" if rr>0 else "SESSION_END_NONPOSITIVE"
    return None

def _sequence_reject(signal, reason):
    """Persist why an audited signal could not become an ML sample."""
    try:
        import csv as _csv
        path=Path(SEQUENCE_REJECTIONS_FILE); path.parent.mkdir(parents=True,exist_ok=True)
        row={"signal_id":str((signal or {}).get("signal_id") or (signal or {}).get("id") or ""),
             "symbol":str((signal or {}).get("stock") or ""),
             "signal_date":str((signal or {}).get("signal_date") or ""),
             "rejected_at":now_text(),"reason":str(reason)}
        with _STORAGE_LOCK:
            exists=path.exists() and path.stat().st_size>0
            with path.open("a",newline="",encoding="utf-8") as fh:
                writer=_csv.DictWriter(fh,fieldnames=list(row))
                if not exists: writer.writeheader()
                writer.writerow(row)
    except Exception as exc:
        backend_record_error("SEQUENCE_REJECTION_LOG",exc)
    return {"eligible":False,"added":0,"reason":str(reason)}


def sequence_dataset_diagnostics(csv_path=SEQUENCE_DATASET_FILE):
    """Explain dataset eligibility, class balance, duplicate IDs and recent sample rejections."""
    import csv as _csv
    path=Path(csv_path); rows=[]; read_error=""
    if path.exists():
        try:
            with path.open("r",newline="",encoding="utf-8-sig") as fh: rows=list(_csv.DictReader(fh))
        except Exception as exc: read_error=str(exc)
    by_id={}; pending=0; invalid_features=0; missing_ids=0
    for row in rows:
        sid=str(row.get("signal_id") or "").strip()
        if not sid: missing_ids+=1; continue
        if str(row.get("label_status") or "").upper()!="AUDITED_FINAL" or not str(row.get("outcome_label") or "").strip():
            pending+=1; continue
        by_id.setdefault(sid,[]).append(row)
    labels={}; duplicate_ids=[]
    for sid, group in by_id.items():
        distinct={str(x.get("outcome_label") or "").strip().upper() for x in group}
        if len(distinct)!=1:
            duplicate_ids.append(sid); continue
        labels[sid]=next(iter(distinct))
        if not any(str(x.get(f"s{n}_{k}") or "").strip() for x in group for n in (3,5,10) for k in SEQUENCE_FEATURE_KEYS):
            invalid_features+=1
    class_counts={}
    for label in labels.values(): class_counts[label]=class_counts.get(label,0)+1
    rejection_counts={}
    if SEQUENCE_REJECTIONS_FILE.exists():
        try:
            with SEQUENCE_REJECTIONS_FILE.open("r",newline="",encoding="utf-8-sig") as fh:
                for row in _csv.DictReader(fh):
                    why=str(row.get("reason") or "Unknown")
                    rejection_counts[why]=rejection_counts.get(why,0)+1
        except Exception: pass
    eligible=len(labels)>=30 and len(class_counts)>=2 and min(class_counts.values() or [0])>=5 and not duplicate_ids and invalid_features==0
    return {"ok":not bool(read_error),"path":str(path),"raw_rows":len(rows),"audited_signals":len(labels),
        "pending_rows":pending,"missing_signal_ids":missing_ids,"conflicting_signal_ids":len(duplicate_ids),
        "feature_empty_signals":invalid_features,"class_counts":class_counts,"rejection_counts":rejection_counts,
        "train_eligible":eligible,"reason":("Ready for chronological validation" if eligible else
        "Need >=30 unique audited signals, >=2 outcome classes, >=5 per class, consistent labels and usable features") if not read_error else read_error}


def sequence_upsert_audited_signal(csv_path, signal, one_min_rows, final_report):
    """One leakage-safe 3/5/10 snapshot per signal, labelled only after final audit."""
    import csv as _csv
    label=_sequence_outcome_label(final_report)
    if not label: return _sequence_reject(signal,"No decisive audited outcome or chronology ambiguous")
    features=_sequence_features_at_signal(signal,one_min_rows)
    if not all(features[str(n)].get("available") for n in (3,5,10)):
        return _sequence_reject(signal,"Insufficient completed 1-minute candles before signal timestamp")
    sid=str(signal.get("signal_id") or signal.get("id") or "")
    if not sid: return _sequence_reject(signal,"Missing immutable signal ID")
    fill=safe_float(final_report.get("fill_price"),safe_float(signal.get("entry"),None))
    sl=safe_float(signal.get("sl"),None); risk=abs(fill-sl) if fill is not None and sl is not None else None
    mfe_points=safe_float(final_report.get("mfe"),None); mae_points=safe_float(final_report.get("mae"),None)
    # Prefer 1-minute excursions after the audited entry timestamp; retain the
    # validator's 5m excursion only as a fallback when finer evidence is absent.
    if fill is not None and risk and risk>0:
        try:
            entry_dt=parse_iso_timestamp(final_report.get("entry_trigger_time") or "")
            entry_dt=entry_dt.replace(tzinfo=IST) if entry_dt.tzinfo is None else entry_dt.astimezone(IST)
            after=[]
            for bar in one_min_rows or []:
                dt=parse_iso_timestamp(bar.get("timestamp") or bar.get("dt") or "")
                dt=dt.replace(tzinfo=IST) if dt.tzinfo is None else dt.astimezone(IST)
                if dt>=entry_dt: after.append(bar)
            highs=[safe_float(x.get("high"),None) for x in after]; lows=[safe_float(x.get("low"),None) for x in after]
            highs=[x for x in highs if x is not None]; lows=[x for x in lows if x is not None]
            if highs and lows:
                if str(signal.get("direction")).upper()=="LONG":
                    mfe_points=max(highs)-fill; mae_points=fill-min(lows)
                else:
                    mfe_points=fill-min(lows); mae_points=max(highs)-fill
        except Exception:
            pass
    realised=safe_float(final_report.get("realized_r",final_report.get("realised_r")),None)
    row={"signal_id":sid,"symbol":str(signal.get("stock") or ""),"signal_date":str(signal.get("signal_date") or ""),
         "signal_time":str(signal.get("signal_time") or ""),"outcome_label":label,"label_status":"AUDITED_FINAL",
         "mfe_r":round(mfe_points/risk,5) if mfe_points is not None and risk and risk>0 else "",
         "mae_r":round(mae_points/risk,5) if mae_points is not None and risk and risk>0 else "",
         "realized_r":realised if realised is not None else "",
         "feature_version":"SEQ_1M_V1","label_version":"ADAPTIVE_V1"}
    for n in (3,5,10):
        item=features[str(n)]
        for k in SEQUENCE_FEATURE_KEYS: row[f"s{n}_{k}"]=item.get("features",{}).get(k)
    fields=list(row.keys()); path=Path(csv_path); path.parent.mkdir(parents=True,exist_ok=True)
    existing=[]
    if path.exists():
        with path.open("r",newline="",encoding="utf-8-sig") as fh: existing=list(_csv.DictReader(fh))
    if any(str(x.get("signal_id"))==sid for x in existing):
        return {"eligible":True,"added":0,"reason":"Signal already present; immutable sample not overwritten"}
    existing.append(row)
    tmp=path.with_suffix(path.suffix+".tmp")
    with tmp.open("w",newline="",encoding="utf-8") as fh:
        writer=_csv.DictWriter(fh,fieldnames=fields,extrasaction="ignore"); writer.writeheader(); writer.writerows(existing)
    os.replace(tmp,path)
    return {"eligible":True,"added":1,"label":label,"signal_id":sid}

def train_hybrid_sequence_models(csv_path=SEQUENCE_DATASET_FILE):
    """Train separate 3/5/10 classifiers and a unified classifier with chronological signal split."""
    import csv as _csv, pickle
    try:
        import numpy as np
        from sklearn.ensemble import RandomForestClassifier, RandomForestRegressor
        from sklearn.impute import SimpleImputer
        from sklearn.pipeline import Pipeline
        from sklearn.metrics import balanced_accuracy_score, mean_absolute_error
    except ImportError as exc: return {"trained":False,"reason":"scikit-learn/numpy unavailable: "+str(exc)}
    path=Path(csv_path)
    if not path.exists(): return {"trained":False,"reason":"Sequence outcome CSV does not exist yet"}
    with path.open("r",newline="",encoding="utf-8-sig") as fh: rows=list(_csv.DictReader(fh))
    rows=[r for r in rows if str(r.get("label_status") or "").upper()=="AUDITED_FINAL" and r.get("outcome_label")]
    grouped={}
    for r in rows:
        sid=str(r.get("signal_id") or "").strip()
        if sid: grouped.setdefault(sid,[]).append(r)
    conflicts={sid for sid,group in grouped.items() if len({str(x.get("outcome_label") or "").upper() for x in group})!=1}
    unique={sid:group[0] for sid,group in grouped.items() if sid not in conflicts}
    ordered=sorted(unique.values(),key=lambda r:(str(r.get("signal_date") or "9999"),str(r.get("signal_time") or ""),str(r.get("signal_id") or "")))
    labels={str(r.get("signal_id")):str(r.get("outcome_label")).upper() for r in ordered}
    class_counts={}
    for label in labels.values(): class_counts[label]=class_counts.get(label,0)+1
    if len(ordered)<30 or len(class_counts)<2 or min(class_counts.values() or [0])<5 or conflicts:
        return {"trained":False,"samples":len(ordered),"class_counts":class_counts,"conflicting_signals":len(conflicts),
            "reason":"Training gate: need >=30 unique audited signals, >=2 outcome classes, >=5 per class and consistent labels"}
    # Require usable feature coverage for each horizon before attempting fit.
    for n in (3,5,10):
        cols=[f"s{n}_{k}" for k in SEQUENCE_FEATURE_KEYS]
        usable=sum(any(str(r.get(c) or "").strip() for c in cols) for r in ordered)
        if usable < 30:
            return {"trained":False,"samples":len(ordered),"class_counts":class_counts,
                "reason":f"Training blocked: {usable} signals have no usable {n}-candle feature vector"}
    cut=max(1,min(len(ordered)-1,int(len(ordered)*0.75)))
    train_rows,test_rows=ordered[:cut],ordered[cut:]
    if len({r["outcome_label"] for r in train_rows})<2 or len({r["outcome_label"] for r in test_rows})<2:
        return {"trained":False,"samples":len(ordered),"reason":"Chronological train/test periods do not both contain at least two classes"}
    specs={str(n):[f"s{n}_{k}" for k in SEQUENCE_FEATURE_KEYS] for n in (3,5,10)}
    specs["unified"]=specs["3"]+specs["5"]+specs["10"]
    results={}; SEQUENCE_MODEL_DIR.mkdir(parents=True,exist_ok=True)
    for name,cols in specs.items():
        def matrix(rs):
            return np.asarray([[float(r[c]) if r.get(c) not in (None,"") else np.nan for c in cols] for r in rs],dtype=float)
        Xtr,Xte=matrix(train_rows),matrix(test_rows); ytr=np.asarray([r["outcome_label"] for r in train_rows]); yte=np.asarray([r["outcome_label"] for r in test_rows])
        model=Pipeline([("imputer",SimpleImputer(strategy="median",add_indicator=True)),
            ("classifier",RandomForestClassifier(n_estimators=300,min_samples_leaf=2,class_weight="balanced_subsample",random_state=42,n_jobs=-1))])
        model.fit(Xtr,ytr); score=float(balanced_accuracy_score(yte,model.predict(Xte)))
        regressors={}; regression_mae={}
        for target in ("mfe_r","mae_r","realized_r"):
            labelled=[r for r in ordered if r.get(target) not in (None,"")]
            if len(labelled)<30: continue
            reg_cut=max(1,min(len(labelled)-1,int(len(labelled)*0.75)))
            reg_train,reg_test=labelled[:reg_cut],labelled[reg_cut:]
            if len(reg_train)<10 or len(reg_test)<5: continue
            RXtr=matrix(reg_train); RXte=matrix(reg_test)
            rytr=np.asarray([float(r[target]) for r in reg_train]); ryte=np.asarray([float(r[target]) for r in reg_test])
            reg=Pipeline([("imputer",SimpleImputer(strategy="median",add_indicator=True)),
                ("regressor",RandomForestRegressor(n_estimators=250,min_samples_leaf=2,random_state=43,n_jobs=-1))])
            reg.fit(RXtr,rytr); regressors[target]=reg
            regression_mae[target]=round(float(mean_absolute_error(ryte,reg.predict(RXte))),4)
        out=SEQUENCE_MODEL_FILES[name]; tmp=out.with_suffix(out.suffix+".tmp")
        with tmp.open("wb") as fh: pickle.dump({"model":model,"regressors":regressors,"regression_mae":regression_mae,
            "features":cols,"model_name":name,"trained_at":now_text(),"feature_version":"SEQ_1M_V1",
            "label_version":"ADAPTIVE_V1","chronological_holdout":True,"training_signals":len(train_rows),
            "test_signals":len(test_rows),"test_balanced_accuracy":score},fh,pickle.HIGHEST_PROTOCOL)
        os.replace(tmp,out); results[name]={"balanced_accuracy":round(score,4),"regression_mae":regression_mae}
    return {"trained":True,"samples":len(ordered),"training_signals":len(train_rows),"test_signals":len(test_rows),"class_counts":class_counts,"balanced_accuracy":results}

def predict_hybrid_sequence_models(sequence_report):
    """Research-only inference; unavailable models are reported, never fabricated."""
    import pickle
    try: import numpy as np
    except ImportError: return {"available":False,"reason":"NUMPY_UNAVAILABLE"}
    outputs={}
    for name in ("3","5","10","unified"):
        path=SEQUENCE_MODEL_FILES[name]
        if not path.exists(): outputs[name]={"available":False,"reason":"MODEL_NOT_TRAINED"}; continue
        try:
            with path.open("rb") as fh: payload=pickle.load(fh)
            cols=payload.get("features",[])
            if name=="unified": feats={f"s{n}_{k}":sequence_report.get("engines",{}).get(str(n),{}).get("features",{}).get(k) for n in (3,5,10) for k in SEQUENCE_FEATURE_KEYS}
            else: feats={f"s{name}_{k}":sequence_report.get("engines",{}).get(name,{}).get("features",{}).get(k) for k in SEQUENCE_FEATURE_KEYS}
            if not all(feats.get(c) is not None for c in cols): outputs[name]={"available":False,"reason":"FEATURES_INCOMPLETE"}; continue
            x=np.asarray([[float(feats[c]) for c in cols]],dtype=float); model=payload["model"]
            predictions={}
            for target,regressor in (payload.get("regressors") or {}).items():
                try: predictions["expected_"+target]=round(float(regressor.predict(x)[0]),3)
                except Exception: predictions["expected_"+target]=None
            outputs[name]={"available":True,"predicted_class":str(model.predict(x)[0]),**predictions,
                "model_accuracy":payload.get("test_balanced_accuracy"),"regression_mae":payload.get("regression_mae",{}),
                "trained_at":payload.get("trained_at"),"role":"RESEARCH_ONLY_NOT_A_TRADE_DECISION"}
        except Exception as exc: outputs[name]={"available":False,"reason":"INFERENCE_ERROR: "+str(exc)}
    return outputs

def classify_full_session_pattern(rows):
    """Classify the latest trading session's full intraday price-action structure.

    Uses only available OHLCV bars from the latest session date. Scores are
    structural evidence rankings, never probabilities or trade instructions.
    """
    valid=[]
    for raw in (rows or []):
        if not isinstance(raw, dict):
            continue
        try:
            o,h,l,c=(float(raw[k]) for k in ("open","high","low","close"))
            if min(o,h,l,c)<=0 or h<max(o,l,c) or l>min(o,c):
                continue
            ts=str(raw.get("timestamp") or raw.get("datetime") or raw.get("dt") or "")
            valid.append({"open":o,"high":h,"low":l,"close":c,"volume":safe_float(raw.get("volume"),0.0) or 0.0,"timestamp":ts})
        except Exception:
            continue
    if len(valid)<12:
        return {"available":False,"pattern":"INSUFFICIENT_SESSION_DATA","reason":"Need at least 12 valid session candles.","count":len(valid)}
    valid.sort(key=lambda x:x["timestamp"])
    # Do not mix sessions: retain only the date represented by the latest bar.
    latest_date=valid[-1]["timestamp"][:10]
    session=[x for x in valid if x["timestamp"][:10]==latest_date] if latest_date else valid
    if len(session)<12:
        return {"available":False,"pattern":"INSUFFICIENT_SESSION_DATA","reason":"Need at least 12 candles for the latest session.","count":len(session)}
    n=len(session)
    first=session[0]["open"]
    last=session[-1]["close"]
    session_high=max(x["high"] for x in session)
    session_low=min(x["low"] for x in session)
    total_range=max(session_high-session_low,1e-9)
    net_pct=(last-first)/first*100.0 if first else 0.0
    close_location=(last-session_low)/total_range
    # Compare early-session extreme with the later trough, then measure recovery.
    early_end=max(3,int(n*0.35))
    early=session[:early_end]
    early_high=max(x["high"] for x in early)
    early_low=min(x["low"] for x in early)
    later=session[early_end:]
    trough_row=min(later,key=lambda x:x["low"]) if later else min(session,key=lambda x:x["low"])
    trough=trough_row["low"]
    peak_row=max(early,key=lambda x:x["high"])
    peak=peak_row["high"]
    selloff=max(0.0,peak-trough)
    recovery=max(0.0,last-trough)
    recovery_ratio=min(2.0,recovery/selloff) if selloff>0 else 0.0
    drawdown_pct=(selloff/peak*100.0) if peak else 0.0
    # Compare the last quarter's close displacement and ranges for a late expansion.
    tail=session[max(0,int(n*0.75)):]
    tail_high=max(x["high"] for x in tail)
    tail_low=min(x["low"] for x in tail)
    tail_range=tail_high-tail_low
    avg_range=sum(x["high"]-x["low"] for x in session)/n
    if drawdown_pct>=0.35 and recovery_ratio>=0.55 and close_location>=0.45:
        pattern="BEARISH_IMPULSE → BASE → BULLISH_RECOVERY"
        phases="Opening high / selloff → base formation → higher-low recovery"
        bias="BULLISH_RECOVERY_ATTEMPT"
    elif drawdown_pct>=0.75 and 0.30<=recovery_ratio<0.55:
        pattern="WIDE-RANGE SELL-OFF → PARTIAL RECOVERY"
        phases="Early-session peak → deep intraday sell-off → partial recovery; full reversal not confirmed"
        bias="NEUTRAL_RECOVERY_ATTEMPT"
    elif drawdown_pct>=0.35 and recovery_ratio<0.30:
        pattern="BEARISH_IMPULSE → WEAK BASE / CONSOLIDATION"
        phases="Opening rejection → strong selloff → limited recovery / sideways base"
        bias="BEARISH"
    elif net_pct>=0.35 and close_location>=0.70:
        pattern="BULLISH INTRADAY TREND / LATE STRENGTH"
        phases="Higher price acceptance → upward continuation → strong session close"
        bias="BULLISH"
    elif net_pct<=-0.35 and close_location<=0.30:
        pattern="BEARISH INTRADAY TREND / WEAK CLOSE"
        phases="Lower price acceptance → downward continuation → weak session close"
        bias="BEARISH"
    elif total_range/max(first,1e-9)*100.0 < 1.0 and abs(net_pct)<0.25:
        pattern="NARROW INTRADAY RANGE"
        phases="Contained session range → two-sided rotation → no directional resolution"
        bias="NEUTRAL"
    else:
        pattern="MIXED WIDE-RANGE INTRADAY ROTATION"
        phases="Alternating buyer/seller control → wide session range → no clean full-session trend"
        bias="MIXED"
    # Classify the latest quarter separately; this must not overwrite the full-session pattern.
    tail_count=max(3, len(tail))
    tail_net_pct=((tail[-1]["close"]-tail[0]["open"])/max(tail[0]["open"],1e-9))*100.0 if tail else 0.0
    tail_avg_range=(sum(x["high"]-x["low"] for x in tail)/max(1,len(tail))) if tail else 0.0
    if tail and tail_range<=max(avg_range*tail_count*0.65,total_range*0.18):
        live_state="LATE-SESSION COMPRESSION"
    elif tail_net_pct>=0.20 and close_location>=0.55:
        live_state="LATE BULLISH RECOVERY"
    elif tail_net_pct<=-0.20 and close_location<=0.45:
        live_state="LATE BEARISH PRESSURE"
    else:
        live_state="LATE TWO-SIDED ROTATION"
    late_range_pct=(tail_range/total_range*100.0) if total_range else 0.0
    # Evidence score measures how clearly the measured structure supports its label.
    strength=min(100.0, 35.0 + min(35.0,drawdown_pct*35.0) + min(20.0,abs(net_pct)*12.0) + min(10.0,abs(close_location-0.5)*20.0))
    return {"available":True,"session_date":latest_date,"count":n,"pattern":pattern,"phases":phases,
        "bias":bias,"evidence_score":round(strength,1),"open":round(first,2),"high":round(session_high,2),
        "low":round(session_low,2),"close":round(last,2),"net_return_pct":round(net_pct,3),
        "early_peak":round(peak,2),"post_peak_trough":round(trough,2),
        "selloff_pct":round(drawdown_pct,3),"recovery_ratio":round(recovery_ratio,2),
        "close_location_pct":round(close_location*100,1),"live_state":live_state,
        "late_range_pct":round(late_range_pct,1),"late_net_pct":round(tail_net_pct,3),
        "chart_rows":session,
        "role":"FULL_SESSION_STRUCTURAL_CLASSIFICATION_NOT_A_TRADE_SIGNAL"}


def track_candle_intelligence(signal, rows):
    """Descriptive candle behaviour plus nearest prior breakout/resistance/support zones."""
    rows = [x for x in (rows or []) if all(safe_float(x.get(k), None) is not None
             for k in ("open", "high", "low", "close"))]
    rows.sort(key=lambda x: str(x.get("timestamp") or x.get("dt") or ""))
    if len(rows) < 3:
        return {"state":"INSUFFICIENT_EVIDENCE", "note":"At least 3 completed candles are required.",
                "breakout":None, "resistance":None, "support":None,
                "breakout_distance_pct":None, "resistance_distance_pct":None,
                "volume_state":"UNKNOWN"}
    side = str((signal or {}).get("direction", "UNKNOWN")).upper()
    directional_known = side in ("LONG", "SHORT")
    recent = rows[-min(30, len(rows)):]
    last = rows[-1]
    last3 = rows[-3:]
    close = safe_float(last.get("close"), 0.0)

    # Use completed candles before the latest 3 to avoid defining the level from the
    # same candle being tested. For LONG, resistance is the nearest prior swing high
    # above current close; for SHORT, support is the nearest prior swing low below it.
    prior = recent[:-3] if len(recent) > 3 else recent[:-1]
    prior_highs = [safe_float(x.get("high"), None) for x in prior]
    prior_lows = [safe_float(x.get("low"), None) for x in prior]
    prior_highs = [v for v in prior_highs if v is not None]
    prior_lows = [v for v in prior_lows if v is not None]
    breakout = max(prior_highs) if prior_highs else None

    # Simple 3-bar pivot detection across available history.
    swing_highs, swing_lows = [], []
    for i in range(1, len(recent)-1):
        h0 = safe_float(recent[i-1].get("high"), None)
        h1 = safe_float(recent[i].get("high"), None)
        h2 = safe_float(recent[i+1].get("high"), None)
        l0 = safe_float(recent[i-1].get("low"), None)
        l1 = safe_float(recent[i].get("low"), None)
        l2 = safe_float(recent[i+1].get("low"), None)
        if None not in (h0,h1,h2) and h1 >= h0 and h1 >= h2:
            swing_highs.append(h1)
        if None not in (l0,l1,l2) and l1 <= l0 and l1 <= l2:
            swing_lows.append(l1)

    above = sorted(set(v for v in (swing_highs + prior_highs) if v > close))
    below = sorted(set(v for v in (swing_lows + prior_lows) if v < close), reverse=True)
    resistance = above[0] if above else None
    support = below[0] if below else (min(prior_lows) if prior_lows else None)

    # If price has already cleared the prior range, report that breakout as achieved
    # and show the next overhead resistance separately.
    breakout_state = ("ABOVE PRIOR RANGE" if breakout is not None and close > breakout else
                      "BELOW PRIOR RANGE" if breakout is not None and close < breakout else
                      "AT PRIOR RANGE" if breakout is not None else "UNAVAILABLE")
    breakout_distance = ((close-breakout)/breakout*100.0) if breakout else None
    resistance_distance = ((resistance-close)/close*100.0) if resistance and close else None
    support_distance = ((close-support)/close*100.0) if support and close else None

    volumes = [safe_float(x.get("volume"), None) for x in rows[-21:]]
    valid_vol = [v for v in volumes if v is not None and v > 0]
    avg_vol = (sum(valid_vol[:-1]) / len(valid_vol[:-1])) if len(valid_vol) > 1 else None
    last_vol = safe_float(last.get("volume"), None)
    vol_ratio = (last_vol / avg_vol) if avg_vol and last_vol is not None else None
    bull = sum(1 for x in last3 if safe_float(x.get("close"),0) > safe_float(x.get("open"),0))
    bear = sum(1 for x in last3 if safe_float(x.get("close"),0) < safe_float(x.get("open"),0))
    bodies, ranges, upper_wicks, lower_wicks = [], [], [], []
    for x in last3:
        o,h,l,c = [safe_float(x.get(k),0.0) for k in ("open","high","low","close")]
        bodies.append(abs(c-o)); ranges.append(max(0.0,h-l))
        upper_wicks.append(max(0.0,h-max(o,c)))
        lower_wicks.append(max(0.0,min(o,c)-l))
    total_range = sum(ranges)
    body_ratio = sum(bodies)/total_range if total_range>0 else 0.0
    upper_ratio = sum(upper_wicks)/total_range if total_range>0 else 0.0
    lower_ratio = sum(lower_wicks)/total_range if total_range>0 else 0.0
    closes = [safe_float(x.get("close"),0.0) for x in last3]
    avg_range = sum(ranges)/len(ranges) if ranges else 0.0
    aligned_move = (closes[-1]-closes[0]) * (1 if side=="LONG" else -1) if directional_known else 0.0
    weakening = directional_known and aligned_move < -avg_range*0.25 and (bear >= 2 if side=="LONG" else bull >= 2)
    continuing = directional_known and aligned_move > avg_range*0.25 and (bull >= 2 if side=="LONG" else bear >= 2)
    state = ("MOMENTUM_DECAY" if weakening else "DIRECTIONAL_CONTINUATION" if continuing else "PULLBACK_OR_CONSOLIDATION") if directional_known else "CANDLE_STRUCTURE_ONLY"
    if upper_ratio >= 0.35 and side == "LONG":
        state += " | UPPER_WICK_REJECTION"
    elif lower_ratio >= 0.35 and side == "SHORT":
        state += " | LOWER_WICK_REJECTION"
    elif body_ratio < 0.25:
        state += " | LOW_BODY_INDECISION"
    if vol_ratio is None: volume_state = "UNAVAILABLE"
    elif vol_ratio >= 1.5: volume_state = "EXPANDING (%.2fx)" % vol_ratio
    elif vol_ratio < 0.7: volume_state = "CONTRACTING (%.2fx)" % vol_ratio
    else: volume_state = "NORMAL (%.2fx)" % vol_ratio
    return {
        "state":state, "breakout":breakout, "breakout_state":breakout_state,
        "breakout_distance_pct":round(breakout_distance,3) if breakout_distance is not None else None,
        "resistance":resistance, "resistance_distance_pct":round(resistance_distance,3) if resistance_distance is not None else None,
        "support":support, "support_distance_pct":round(support_distance,3) if support_distance is not None else None,
        "close":close, "volume_state":volume_state, "volume_ratio":round(vol_ratio,2) if vol_ratio is not None else None,
        "bull_candles":bull, "bear_candles":bear,
        "body_ratio_pct":round(body_ratio*100,1), "upper_wick_ratio_pct":round(upper_ratio*100,1),
        "lower_wick_ratio_pct":round(lower_ratio*100,1),
        "last_timestamp":str(last.get("timestamp") or last.get("dt") or "UNKNOWN"),
        "note":"Breakout is prior-range structure; resistance/support are recent swing estimates, not guaranteed levels."
    }


class SignalDoctorApp(App):
    def __init__(self, **kw):
        super().__init__(**kw)
        # Before sign-in, point every data reader at an isolated empty namespace.
        # This prevents even pre-built tabs from reading the old shared local files.
        activate_user_storage("UNAUTHENTICATED_LOCKED_NAMESPACE")
        self.signals = []  # loaded only after the real Firebase UID is activated
        self.auto_event = None
        self.busy = False
        self.network_buttons = []
        self.latest_report_text = ""
        self.activity_text = ""
        self.latest_summary_text = ""
        self.lock = threading.RLock()
        self.settings = load_settings()
        self.settings["firebase_api_key"] = FIREBASE_WEB_API_KEY.strip() or self.settings.get("firebase_api_key", "")
        self.settings["firebase_project_id"] = FIREBASE_PROJECT_ID.strip() or self.settings.get("firebase_project_id", "")
        self.firebase = FirebaseCloud(self.settings.get("firebase_api_key", ""), self.settings.get("firebase_project_id", ""))
        self._auth_restore_started = False
        self.auto_pause_date = ""
        self._clear_armed = 0.0
        self.form_date = ""
        self.fields = {}
        self.direction_value = "LONG"
        self.input_mode = "MANUAL"
        self.pending_signal = None
        self.stock_suggestion_buttons = []
        self.import_input = None
        self.import_panel = None
        self.preview_label = None
        self._last_structured_report = None
        self._last_report_signal_key = None
        self.tiles = {"levels": {}, "seq": {}, "exc": {}, "model": {}}
        self.candle_evidence = {}
        self._last_validated_signal = {}

    def button(self, text, cb, accent, network=False, small=False):
        b = PolishedButton(text=text, accent=accent)
        if small:
            b.font_size, b.height = "10sp", dp(40)
        b.bind(on_release=lambda *_: cb())
        if network:
            self.network_buttons.append(b)
        return b

    def scroll(self, content):
        s = ScrollView(do_scroll_x=False, bar_width=dp(3), effect_cls=ScrollEffect,
                       scroll_type=["bars", "content"], scroll_timeout=70, scroll_distance=dp(15))
        s.add_widget(content)
        return s

    def content(self):
        c = BoxLayout(orientation="vertical", spacing=dp(8),
                      padding=[dp(6), dp(6), dp(6), dp(90)], size_hint_y=None)
        c.bind(minimum_height=c.setter("height"))
        return c

    def tile_card(self, title, color, specs, store, cls=Tile, extra=None):
        th = cls.HEIGHT
        rows = (len(specs) + 1) // 2
        grid_h = rows * th + (rows - 1) * 5
        extra_h = 24 if extra is not None else 0
        children = 3 if extra is not None else 2
        card = RoundedPanel(orientation="vertical", spacing=dp(5), padding=dp(8), size_hint_y=None,
                            height=dp(16 + 26 + grid_h + extra_h + 5 * (children - 1)))
        card.add_widget(section_header(title, color))
        grid = GridLayout(cols=2, spacing=dp(5), size_hint_y=None, height=dp(grid_h))
        for key, label, accent in specs:
            t = cls(label, accent)
            store[key] = t
            grid.add_widget(t)
        card.add_widget(grid)
        if extra is not None:
            card.add_widget(extra)
        return card

    def text_input(self, **kw):
        base = dict(multiline=False, background_normal="", background_active="",
                    background_color=rgba(THEME["input"]), foreground_color=rgba(THEME["text"]),
                    hint_text_color=rgba("#475569"), cursor_color=rgba(THEME["green"]),
                    font_size="14sp", padding=[dp(10), dp(10), dp(8), dp(8)])
        base.update(kw)
        return TextInput(**base)

    def build(self):
        try:
            backend_init()
        except Exception as exc:
            backend_record_error("STARTUP", exc)
        self.title = APP_TITLE
        Window.clearcolor = rgba(THEME["bg"])

        self.root_sm = ScreenManager(transition=FadeTransition(duration=0.16))
        auth_screen = Screen(name="auth")
        auth_screen.add_widget(self.build_login_screen())
        self.root_sm.add_widget(auth_screen)

        app_screen = Screen(name="app")
        shell = BoxLayout(orientation="vertical", spacing=dp(4), padding=dp(4))
        shell.add_widget(self.build_header())
        self.sm = ScreenManager(transition=FadeTransition(duration=0.12))
        for screen in (self.build_main(), self.build_report(), self.build_v8_report(), self.build_scanner(), self.build_setup_history(), self.build_candle_tracker(), self.build_active_watchlist(), self.build_ml_intelligence(), self.build_more(), self.build_admin()):
            self.sm.add_widget(screen)
        shell.add_widget(self.sm)

        nav = RoundedPanel(orientation="vertical", spacing=dp(3), padding=dp(3), size_hint_y=None, height=dp(128), bg="#0B0E14", border="#1E293B")
        nav_grid = GridLayout(cols=3, rows=3, spacing=dp(4), size_hint_y=None, height=dp(120))
        for label, name in (("SIGNAL","main"),("REPORT","report"),("INTELLIGENCE","scanner"),("SETUPS","setup_history"),("TRACK","candle_tracker"),("WATCHLIST","active_watchlist"),("MORE","more")):
            button = self.button(label, lambda n=name: self.show(n), "#1E3A8A" if name == "main" else "#131823", small=True)
            button.size_hint_x = 1; button.height = dp(37); button.font_size = "9sp"; button.text_size = (None,None)
            nav_grid.add_widget(button)
        nav.add_widget(nav_grid); shell.add_widget(nav)
        self.admin_nav_button = self.button("ADMIN", lambda: self.show("admin"), "#4C1D95", small=True)
        self.admin_nav_button.disabled = True; self.admin_nav_button.opacity = 0
        self.admin_nav_button.size_hint_x = 1; self.admin_nav_button.height = dp(37); self.admin_nav_button.font_size = "9sp"
        nav_grid.add_widget(self.admin_nav_button)
        app_screen.add_widget(shell); self.root_sm.add_widget(app_screen)
        self.root_sm.current = "auth"
        Clock.schedule_once(lambda *_: self._restore_auth_session(), 0.25)
        return self.root_sm

    def build_login_screen(self):
        root = BoxLayout(orientation="vertical", padding=dp(18), spacing=dp(12))
        root.add_widget(Widget(size_hint_y=0.25))
        panel = RoundedPanel(orientation="vertical", spacing=dp(10), padding=dp(16), size_hint_y=None, height=dp(390), bg="#111827", border="#263244")
        panel.add_widget(section_header("SIGNAL DOCTOR PRO", THEME["green"]))
        panel.add_widget(LeftLabel(text="[color=#94A3B8]Secure Firebase sign-in required to open the application[/color]", size_hint_y=None, height=dp(42)))
        self.login_email_input = self.text_input(hint_text="Email address", size_hint_y=None, height=dp(46), font_size="14sp")
        self.login_password_input = self.text_input(hint_text="Password", password=True, size_hint_y=None, height=dp(46), font_size="14sp")
        panel.add_widget(self.login_email_input); panel.add_widget(self.login_password_input)
        panel.add_widget(self.button("LOGIN", self.login_screen_submit, "#1E3A8A"))
        panel.add_widget(self.button("CREATE ACCOUNT", self.login_screen_signup, "#064E3B"))
        panel.add_widget(self.button("RESET PASSWORD", self.login_screen_reset, "#334155", small=True))
        self.login_status = LeftLabel(text="[color=#FBBF24]Checking saved sign-in…[/color]", size_hint_y=None, height=dp(54))
        panel.add_widget(self.login_status); root.add_widget(panel); root.add_widget(Widget(size_hint_y=0.25))
        return root

    def _auth_status(self, message, color="#FBBF24"):
        safe = escape_markup(str(message))
        if hasattr(self, "login_status"): self.login_status.text = f"[color={color}]{safe}[/color]"
        if hasattr(self, "firebase_status"): self.firebase_status.text = f"[color={color}]{safe}[/color]"

    def _reset_account_ui(self):
        """Remove prior-account values from widgets and in-memory report surfaces."""
        self._last_validated_signal = {}
        for field in getattr(self, "fields", {}).values():
            try: field.text = ""
            except Exception: pass
        for group in getattr(self, "tiles", {}).values():
            for tile in group.values():
                try: tile.update("—")
                except Exception: pass
        if hasattr(self, "preview_label"):
            self.preview_label.text = "[color=#64748B][size=11sp]Preview signal parameters before validation.[/size][/color]"
        if hasattr(self, "banner"):
            self.banner.update("READY FOR ACCOUNT DATA", "READY", "#111B2D", "#1E293B", THEME["blue_dark"])
        if hasattr(self, "verdict_label"):
            self.verdict_label.text = "[b][color=#10B981][size=16sp]WAITING FOR VALIDATION[/size][/color][/b]"
        if hasattr(self, "verdict_status"):
            self.verdict_status.text = "[color=#94A3B8][size=10sp]No validated signal yet.[/size][/color]"
        if hasattr(self, "output"):
            self.output.text = ""
        if hasattr(self, "report_candle_timeline"):
            self.report_candle_timeline.text = ""
        if hasattr(self, "amb_label"):
            self.amb_label.text = "[color=#94A3B8]No ambiguous sequence[/color]"
        if hasattr(self, "scanner_v8_clear"):
            try: self.scanner_v8_clear()
            except Exception as exc: write_crash_log("ACCOUNT UI RESET", exc)

    def _auth_success(self, _result=None):
        if not self.firebase.is_authenticated:
            self._auth_status("Firebase did not return a valid authenticated session.", "#F87171"); return
        if hasattr(self, "login_password_input"): self.login_password_input.text = ""
        if hasattr(self, "firebase_password_input"): self.firebase_password_input.text = ""
        try:
            activate_user_storage(self.firebase.uid)
            self.settings = load_settings()
            self.settings["firebase_api_key"] = self.firebase.api_key
            self.settings["firebase_project_id"] = self.firebase.project_id
            self.signals = Storage.load_signals()
            self.candle_evidence = _load_candle_evidence()
            self.pending_signal = None
            self.latest_report_text = ""
            self.latest_summary_text = ""
            self._last_structured_report = None
            self._last_report_signal_key = None
            self._reset_account_ui()
            if hasattr(self, "token_input"):
                self.token_input.text = ""
            if hasattr(self, "token_status"):
                self.token_status.text = "[color=#94A3B8]Checking this account's saved token…[/color]"
        except Exception as exc:
            self._auth_status("Account storage could not be opened: " + str(exc), "#F87171")
            self.root_sm.current = "auth"
            return
        self.root_sm.current = "app"
        if self.firebase.session_persistence_error:
            self._auth_status(
                "Login successful, but secure session saving is unavailable in this build. "
                "You may need to login again after restarting. Add cryptography to Android build requirements.",
                "#FBBF24"
            )
        else:
            self._auth_status(
                "Login successful. Secure session saved. Welcome "
                + (self.firebase.email or "user") + ".", "#10B981"
            )
        Clock.schedule_once(lambda *_: self.load_token(silent=True), 0.2)
        Clock.schedule_once(lambda *_: self._ensure_symbols_async(), 1.0)
        threading.Thread(target=self._admin_role_check, daemon=True).start()

    def _restore_auth_session(self):
        if self._auth_restore_started: return
        self._auth_restore_started = True
        self._auth_status("Restoring secure session…", "#FBBF24")
        def worker():
            try:
                restored = self.firebase.restore_session()
                if restored: Clock.schedule_once(lambda *_: self._auth_success(), 0)
                else: Clock.schedule_once(lambda *_: self._auth_status("Please login to continue.", "#94A3B8"), 0)
            except Exception as exc:
                Clock.schedule_once(lambda *_: self._auth_status("Sign-in required: " + str(exc), "#F87171"), 0)
        threading.Thread(target=worker, daemon=True).start()

    def login_screen_submit(self):
        self._firebase_save_config()
        email, password = self.login_email_input.text.strip(), self.login_password_input.text
        if not email or not password: self._auth_status("Enter email and password.", "#F87171"); return
        self._firebase_async("Login", lambda: self.firebase.login(email,password), self._auth_success)

    def login_screen_signup(self):
        self._firebase_save_config()
        email, password = self.login_email_input.text.strip(), self.login_password_input.text
        if not email or len(password) < 6: self._auth_status("Enter email and a password with at least 6 characters.", "#F87171"); return
        self._firebase_async("Account creation", lambda: self.firebase.signup(email,password), self._auth_success)

    def login_screen_reset(self):
        self._firebase_save_config()
        email = self.login_email_input.text.strip()
        if not email: self._auth_status("Enter your account email first.", "#F87171"); return
        self._firebase_async("Password reset email", lambda: self.firebase.reset_password(email))

    def show(self, name):
        if not getattr(self, "firebase", None) or not self.firebase.is_authenticated:
            if hasattr(self, "root_sm"): self.root_sm.current = "auth"
            return
        previous = self.sm.current
        self.sm.current = name
        # Every tab opens at its top; prevent a restored scroll offset from hiding
        # the first report heading beneath the fixed application header.
        try:
            target = self.sm.get_screen(name)
            for child in target.children:
                if isinstance(child, ScrollView):
                    Clock.schedule_once(lambda _dt, view=child: setattr(view, "scroll_y", 1), 0)
        except Exception as exc:
            write_crash_log("TAB SCROLL RESET", exc)
        # Auto-populate the card report when entering Track from another tab.
        # capture_candle_evidence() may call show("candle_tracker") itself;
        # the previous/current guard prevents a refresh loop.
        if name == "candle_tracker" and previous != "candle_tracker":
            try:
                Clock.schedule_once(lambda _dt: self.capture_candle_evidence(), 0.05)
            except Exception as exc:
                write_crash_log("TRACK AUTO REFRESH", exc)
        if name == "active_watchlist":
            Clock.schedule_once(lambda _dt: self.refresh_active_watchlist(), 0)

    def build_header(self):
        h = RoundedPanel(orientation="horizontal", spacing=dp(8), padding=[dp(10), dp(6)],
                         size_hint_y=None, height=dp(58), bg="#0F172A", border="#1E293B", radius=12)
        box = BoxLayout(orientation="vertical")
        box.add_widget(LeftLabel(
            text="[b][size=17sp]SIGNAL DOCTOR [color=#10B981]PRO[/color][/size][/b]",
            size_hint_y=None, height=dp(26)))
        box.add_widget(LeftLabel(text="[color=#64748B][size=10sp]V5.4.18 Account-Isolated Storage + Secure Token UI[/size][/color]",
                                 size_hint_y=None, height=dp(20)))
        h.add_widget(box)
        self.header_badge = StatusBadge(size_hint_x=None, width=dp(85))
        self.header_badge.update("READY", THEME["blue_dark"])
        h.add_widget(self.header_badge)
        return h

    def build_main(self):
        screen = Screen(name="main")
        root = BoxLayout(orientation="vertical", spacing=dp(6))
        c = self.content()

        form = RoundedPanel(orientation="vertical", spacing=dp(6), padding=dp(8),
                            size_hint_y=None, height=dp(16 + 26 + 38 + 6 + 3 * 46 + 2 * 5 + 46 + 6 + 46 + 6 + 38))
        form.add_widget(section_header("SIGNAL CONFIGURATION", THEME["green"]))

        modes = GridLayout(cols=3, spacing=dp(4), size_hint_y=None, height=dp(38))
        modes.add_widget(self.button("MANUAL", lambda: self.set_input_mode("MANUAL"), "#064E3B", small=True))
        modes.add_widget(self.button("PASTE", lambda: self.set_input_mode("PASTE"), "#1E3A8A", small=True))
        modes.add_widget(self.button("SCANNER", lambda: self.set_input_mode("SCANNER"), "#4C1D95", small=True))
        form.add_widget(modes)

        self.import_panel = BoxLayout(orientation="vertical", spacing=dp(4), size_hint_y=None, height=0)
        self.import_input = TextInput(multiline=True, hint_text="Stock: INFY\nDirection: LONG\nDate: 2026-11-16\nTime: 10:15\nEntry: 1500\nSL: 1490\nT1: 1520\nT2: 1540",
                                      size_hint_y=None, height=dp(95), background_normal="",
                                      background_active="", background_color=rgba(THEME["input"]),
                                      foreground_color=rgba(THEME["text"]), hint_text_color=rgba("#475569"),
                                      cursor_color=rgba(THEME["green"]), font_size="12sp")
        self.import_panel.add_widget(self.import_input)
        import_actions = GridLayout(cols=2, spacing=dp(4), size_hint_y=None, height=dp(36))
        import_actions.add_widget(self.button("PASTE CLIPBOARD", self.paste_to_import, "#1E3A8A", small=True))
        import_actions.add_widget(self.button("PARSE PREVIEW", self.preview_import, "#064E3B", small=True))
        self.import_panel.add_widget(import_actions)
        self.import_hint = LeftLabel(text="[color=#64748B][size=10sp]Paste labelled signal text.[/size][/color]",
                                     size_hint_y=None, height=dp(20))
        self.import_panel.add_widget(self.import_hint)
        form.add_widget(self.import_panel)

        stock_row = BoxLayout(orientation="horizontal", spacing=dp(5), size_hint_y=None, height=dp(44))
        stock_row.add_widget(LeftLabel(text="[color=#94A3B8][size=11sp]SYMBOL[/size][/color]", size_hint_x=None, width=dp(70)))
        self.fields["stock"] = self.text_input(hint_text="e.g. INFY", write_tab=False)
        self.fields["stock"].bind(text=self.update_stock_suggestions)
        stock_row.add_widget(self.fields["stock"])
        form.add_widget(stock_row)
        # Fixed-height suggestion strip: typing must not resize/reflow the signal form.
        self.stock_suggestion_box = BoxLayout(orientation="horizontal", spacing=dp(4), size_hint_y=None, height=dp(34))
        form.add_widget(self.stock_suggestion_box)

        direction_row = BoxLayout(orientation="horizontal", spacing=dp(5), size_hint_y=None, height=dp(38))
        direction_row.add_widget(LeftLabel(text="[color=#94A3B8][size=11sp]SIDE[/size][/color]", size_hint_x=None, width=dp(70)))
        self.long_button = self.button("LONG / BUY", lambda: self.set_direction("LONG"), "#064E3B", small=True)
        self.short_button = self.button("SHORT / SELL", lambda: self.set_direction("SHORT"), "#7F1D1D", small=True)
        direction_row.add_widget(self.long_button)
        direction_row.add_widget(self.short_button)
        form.add_widget(direction_row)

        grid = GridLayout(cols=2, spacing=dp(5), size_hint_y=None, height=dp(3 * 46 + 2 * 5))
        order = [
            ("entry", "ENTRY", "e.g. 1296.40"),
            ("sl", "STOP LOSS", "e.g. 1295.40"),
            ("t1", "TARGET 1", "e.g. 1298.40"),
            ("t2", "TARGET 2", "Optional"),
            ("signal_date", "DATE", "YYYY-MM-DD"),
            ("signal_time", "TIME", "HH:MM"),
        ]
        self.fields["signal_date"] = self.text_input(hint_text="YYYY-MM-DD", write_tab=False)
        self.fields["signal_time"] = self.text_input(hint_text="HH:MM", write_tab=False)
        for key, label, hint in order:
            cell = BoxLayout(orientation="vertical", spacing=dp(1), size_hint_y=None, height=dp(46))
            cell.add_widget(LeftLabel(text=f"[color=#94A3B8][size=10sp]{label}[/size][/color]", size_hint_y=None, height=dp(14)))
            filt = "float" if key in ("entry", "sl", "t1", "t2") else None
            ti = self.fields.get(key) or self.text_input(hint_text=hint, input_filter=filt,
                                                         input_type="number" if filt else "text", write_tab=False)
            self.fields[key] = ti
            cell.add_widget(ti)
            grid.add_widget(cell)
        form.add_widget(grid)
        self.direction_hint = LeftLabel(text="[color=#64748B][size=10sp]Direction controls geometric rules.[/size][/color]",
                                        size_hint_y=None, height=dp(20))
        form.add_widget(self.direction_hint)
        c.add_widget(form)
        form.bind(minimum_height=form.setter("height"))

        self.preview_label = LeftLabel(text="[color=#64748B][size=11sp]Preview signal parameters before validation.[/size][/color]",
                                       size_hint_y=None, height=dp(50), valign="top")
        self.preview_label.bind(size=lambda w, *_: setattr(w, "text_size", w.size))
        c.add_widget(self.preview_label)

        self.banner = Banner()
        c.add_widget(self.banner)
        verdict = RoundedPanel(orientation="vertical", spacing=dp(4), padding=dp(8),
                               size_hint_y=None, height=dp(100), bg="#131823", border="#1E293B")
        verdict.add_widget(section_header("LATEST VERDICT", THEME["orange"]))
        self.verdict_label = LeftLabel(text="[b][color=#10B981][size=16sp]WAITING FOR VALIDATION[/size][/color][/b]",
                                       size_hint_y=None, height=dp(30))
        self.verdict_status = LeftLabel(text="[color=#94A3B8][size=10sp]No validated signal yet.[/size][/color]",
                                        size_hint_y=None, height=dp(20))
        verdict.add_widget(self.verdict_label)
        verdict.add_widget(self.verdict_status)
        c.add_widget(verdict)

        act = RoundedPanel(orientation="vertical", spacing=dp(4), padding=dp(8), size_hint_y=None,
                           bg="#131823", border="#1E293B")
        act.bind(minimum_height=act.setter("height"))
        act.add_widget(section_header("ACTIVITY LOG", THEME["blue"]))
        # V3.1: auto-height so long reports / intelligence text are never clipped.
        self.output = AutoHeightLabel(min_height=64, text="", font_size="11sp")
        act.add_widget(self.output)
        c.add_widget(act)

        root.add_widget(self.scroll(c))
        bar = GridLayout(cols=2, spacing=dp(5), size_hint_y=None, height=dp(46))
        bar.add_widget(self.button("PREVIEW SIGNAL", self.preview_current, "#1E3A8A"))
        bar.add_widget(self.button("CONFIRM & VALIDATE", self.confirm_and_validate, "#064E3B", network=True))
        root.add_widget(bar)
        screen.add_widget(root)
        self.set_direction("LONG")
        self.set_input_mode("MANUAL")
        self.fields["signal_date"].text = now_ist().strftime("%Y-%m-%d")
        return screen

    def build_report(self):
        screen = Screen(name="report")
        c = self.content()

        info = RoundedPanel(orientation="vertical", spacing=dp(2), padding=dp(8), size_hint_y=None,
                            height=dp(100), bg="#131823", border="#1E293B")
        info.add_widget(section_header("LIVE ANALYTICS REPORT", THEME["orange"]))
        self.info_stock = LeftLabel(text="[color=#94A3B8]Stock: —[/color]", size_hint_y=None, height=dp(18))
        self.info_time = LeftLabel(text="[color=#94A3B8]Signal Time: —[/color]", size_hint_y=None, height=dp(18))
        self.info_checked = LeftLabel(text="[color=#94A3B8]Checked At: —[/color]", size_hint_y=None, height=dp(18))
        for w in (self.info_stock, self.info_time, self.info_checked):
            info.add_widget(w)
        c.add_widget(info)
        chart_card = RoundedPanel(orientation="vertical", spacing=dp(4), padding=dp(6),
                                 size_hint_y=None, height=dp(290), bg="#111827", border="#263244")
        chart_card.add_widget(section_header("5-MIN CANDLESTICK • OHLC + VOLUME", THEME["blue"]))
        self.signal_chart = SignalCandlestickChart(size_hint_y=None, height=dp(290))
        chart_card.add_widget(self.signal_chart)
        c.add_widget(chart_card)
        timeline_card = RoundedPanel(orientation="vertical", spacing=dp(4), padding=dp(8), size_hint_y=None,
                                     bg="#131823", border="#1E293B")
        timeline_card.bind(minimum_height=timeline_card.setter("height"))
        timeline_card.add_widget(section_header("DETAILED CANDLE EVIDENCE LOG", THEME["purple"]))
        self.report_candle_timeline = TextInput(
            text="Validate signal to populate candle-by-candle evidence.",
            readonly=True, multiline=True, font_size="11sp",
            foreground_color=rgba("#E5E7EB"), background_color=rgba("#0B0E14"),
            cursor_color=rgba("#0B0E14"), selection_color=rgba("#334155"),
            padding=[dp(8), dp(8), dp(8), dp(8)],
            size_hint_y=None, height=dp(260))
        timeline_card.add_widget(self.report_candle_timeline)
        c.add_widget(timeline_card)

        G, R, B, O, P = (THEME[k] for k in ("green", "red", "blue", "orange", "purple"))
        c.add_widget(self.tile_card("LEVELS", G, [
            ("entry", "Entry", G), ("fill", "Fill Price", G), ("cmp", "CMP / Last Close", B),
            ("sl", "Stop Loss", R), ("t1", "Target 1", G), ("t2", "Target 2", G),
            ("move", "Last-Close Move vs Entry", B), ("rr", "R:R (T1 / T2)", B),
            ("risk", "Risk / Share", R), ("qty", "Qty (No Costs)", O)], self.tiles["levels"]))
        self.amb_label = LeftLabel(text="[color=#94A3B8][size=10sp]Ambiguous Sequence: —[/size][/color]",
                                   size_hint_y=None, height=dp(20))
        c.add_widget(self.tile_card("SEQUENCE TRACKER", B, [
            ("entry", "Entry Triggered", B), ("t1", "Target 1 Hit", B),
            ("t2", "Target 2 Hit", B), ("sl", "Stop Loss Hit", B)],
            self.tiles["seq"], cls=ResultTile, extra=self.amb_label))
        c.add_widget(self.tile_card("TRADE EXCURSION", P, [
            ("mfe", "Max Favourable", G), ("mae", "Max Adverse", R),
            ("max", "Max Price Seen", G), ("min", "Min Price Seen", R)], self.tiles["exc"]))
        c.add_widget(self.tile_card("TRADE STATE — EVIDENCE, NOT PROBABILITY", B, [
            ("score", "Live Trade Strength", B), ("t1", "Target 1 Status", G),
            ("t2", "Target 2 Status / Estimate", O), ("sl", "Stop Status", R)], self.tiles["model"]))
        screen.add_widget(self.scroll(c))
        return screen


    def build_candle_tracker(self):
        screen = Screen(name="candle_tracker")
        c = self.content()
        info = RoundedPanel(orientation="vertical", spacing=dp(3), padding=dp(8),
                            size_hint_y=None, height=dp(100), bg="#131823", border="#1E293B")
        info.add_widget(section_header("LIVE TRACKING REPORT", THEME["orange"]))
        self.track_stock = LeftLabel(text="[color=#94A3B8]Stock: —[/color]", size_hint_y=None, height=dp(20))
        self.track_time = LeftLabel(text="[color=#94A3B8]Signal Time: —[/color]", size_hint_y=None, height=dp(20))
        self.track_checked = LeftLabel(text="[color=#94A3B8]Evidence: waiting for capture[/color]", size_hint_y=None, height=dp(20))
        for w in (self.track_stock, self.track_time, self.track_checked): info.add_widget(w)
        c.add_widget(info)
        chart_card = RoundedPanel(orientation="vertical", spacing=dp(4), padding=dp(6),
                                  size_hint_y=None, height=dp(300), bg="#111827", border="#263244")
        chart_card.add_widget(section_header("5-MIN CANDLESTICK • OHLC + VOLUME", THEME["blue"]))
        self.track_chart = SignalCandlestickChart(size_hint_y=None, height=dp(270))
        chart_card.add_widget(self.track_chart)
        c.add_widget(chart_card)
        actions = GridLayout(cols=2, spacing=dp(6), size_hint_y=None, height=dp(46))
        actions.add_widget(self.button("REFRESH / CAPTURE", self.capture_candle_evidence, "#1E3A8A"))
        actions.add_widget(self.button("OPEN FULL REPORT", self.show_report, "#4C1D95"))
        c.add_widget(actions)
        G, R, B, O, P = (THEME[k] for k in ("green", "red", "blue", "orange", "purple"))
        self.track_tiles = {"levels": {}, "sequence": {}, "behaviour": {}, "excursion": {}}
        self.track_state_label = LeftLabel(text="[color=#94A3B8]Tracking state: waiting for candle evidence[/color]",
                                           size_hint_y=None, height=dp(24))
        c.add_widget(self.track_state_label)
        c.add_widget(self.tile_card("BREAKOUT & RESISTANCE LEVELS", B, [
            ("breakout", "Nearest Breakout", B), ("resistance", "Nearest Resistance", R),
            ("support", "Nearest Support", G), ("last_close", "Last Completed Close", B),
            ("breakout_gap", "Breakout Distance", O), ("resistance_gap", "Resistance Distance", R)
        ], self.track_tiles["levels"]))
        self.candle_state_label = LeftLabel(text="[color=#94A3B8]Candle behaviour: waiting for evidence[/color]",
                                            size_hint_y=None, height=dp(24))
        c.add_widget(self.candle_state_label)
        c.add_widget(self.tile_card("CANDLE & VOLUME BEHAVIOUR", P, [
            ("volume", "Volume Behaviour", O), ("bull_bear", "Last 3 Candles", B),
            ("body", "Body / Range", G), ("upper_wick", "Upper Wick", R),
            ("lower_wick", "Lower Wick", O), ("breakout_state", "Breakout Status", B)
        ], self.track_tiles["behaviour"]))
        # V5.4.14: Sequence Tracker and Trade Excursion cards removed from TRACK UI.
        # Lifecycle and excursion calculations remain available to Report/Audit logic.
        self.track_note = LeftLabel(text="[color=#94A3B8][size=10sp]Structural estimates, not guaranteed levels.[/size][/color]",
                                    size_hint_y=None, height=dp(38))
        c.add_widget(self.track_note)
        # V5.4.11+ Candle Behaviour Intelligence: independent 3/5/10 sequence windows.
        self.track_sequence_label = LeftLabel(text="[color=#94A3B8]3/5/10 sequence analysis: waiting for completed 1-minute candles[/color]", size_hint_y=None, height=dp(26))
        c.add_widget(self.track_sequence_label)
        seq_card = RoundedPanel(orientation="vertical", spacing=dp(6), padding=dp(8), size_hint_y=None,
            bg="#131823", border="#1E293B")
        seq_card.bind(minimum_height=seq_card.setter("height"))
        seq_card.add_widget(section_header("3 / 5 / 10 CANDLE SEQUENCE INTELLIGENCE", P))
        seq_source_note = LeftLabel(text="[color=#94A3B8][size=9sp]Fixed-scale evidence bars • scores are NOT win probabilities[/size][/color]",
                                    size_hint_y=None, height=dp(17))
        seq_card.add_widget(seq_source_note)
        self.track_sequence_cards = {}
        for horizon in ("3", "5", "10"):
            horizon_card = SequenceHorizonCard(horizon)
            self.track_sequence_cards[horizon] = horizon_card
            seq_card.add_widget(horizon_card)
        self.track_sequence_fusion_label = LeftLabel(
            text="[b]HYBRID FUSION:[/b] waiting for sequence evidence",
            size_hint_y=None, height=dp(38), valign="middle")
        self.track_sequence_fusion_label.bind(size=lambda w, *_: setattr(w,"text_size",w.size))
        seq_card.add_widget(self.track_sequence_fusion_label)
        self.track_sequence_output = AutoHeightLabel(text="ML model outputs will appear here when audited trained models are available.",
            min_height=dp(72), font_size="10sp", color=rgba("#CBD5E1"),
            size_hint_x=1, valign="top")
        seq_card.add_widget(self.track_sequence_output)
        seq_actions = GridLayout(cols=2, spacing=dp(5), size_hint_y=None, height=dp(42))
        seq_actions.add_widget(self.button("EXPORT SEQUENCE CSV", self.export_sequence_dataset_ui, "#1E3A8A"))
        seq_actions.add_widget(self.button("TRAIN HYBRID ML", self.train_sequence_models_ui, "#065F46"))
        seq_card.add_widget(seq_actions)
        c.add_widget(seq_card)
        # V5.4.17: Compact full-session pattern card with distinct late-session state.
        self.track_full_session_card = FullSessionPatternCard()
        c.add_widget(self.track_full_session_card)
        self.track_outcome_label = LeftLabel(text="[color=#94A3B8]Adaptive outcome: awaiting entry / audit[/color]", size_hint_y=None, height=dp(24))
        c.add_widget(self.track_outcome_label)
        timeline_card = RoundedPanel(orientation="vertical", spacing=dp(4), padding=dp(8),
                                     size_hint_y=None, bg="#131823", border="#1E293B")
        timeline_card.bind(minimum_height=timeline_card.setter("height"))
        timeline_card.add_widget(section_header("UNIFIED 5-MIN CANDLE LIFECYCLE", THEME["purple"]))
        self.track_raw_evidence_button=self.button("VIEW RAW CANDLE EVIDENCE", self.toggle_track_raw_evidence, "#334155", small=True)
        timeline_card.add_widget(self.track_raw_evidence_button)
        self.track_timeline_expanded=False
        self.candle_tracker_output = TextInput(
            text="No saved candle timeline yet.", readonly=True, multiline=True, font_size="11sp",
            foreground_color=rgba("#E5E7EB"), background_color=rgba("#0B0E14"),
            cursor_color=rgba("#0B0E14"), selection_color=rgba("#334155"),
            padding=[dp(8),dp(8),dp(8),dp(8)], size_hint_y=None, height=0, opacity=0, disabled=True)
        timeline_card.add_widget(self.candle_tracker_output)
        c.add_widget(timeline_card)
        screen.add_widget(self.scroll(c))
        return screen

    def capture_candle_evidence(self):
        """Resolve one coherent signal+candle snapshot and populate Track cards."""
        report = dict(self._last_structured_report or {})
        signal = dict(self._last_validated_signal or {})
        candles = list(report.get("_chart_candles") or report.get("chart_candles") or report.get("candles") or [])
        sid = str(signal.get("signal_id") or signal.get("id") or "")

        def stamp(rows):
            if not rows:
                return ""
            return str(rows[-1].get("timestamp") or rows[-1].get("datetime") or rows[-1].get("dt") or "")

        def norm_rows(rows):
            out = []
            for raw in (rows or []):
                if not isinstance(raw, dict):
                    continue
                x = dict(raw)
                aliases = {"open":("open","o"), "high":("high","h"), "low":("low","l"),
                           "close":("close","c"), "volume":("volume","vol","v")}
                for target, names in aliases.items():
                    if x.get(target) is None:
                        for name in names:
                            if x.get(name) is not None:
                                x[target] = x.get(name)
                                break
                if all(safe_float(x.get(k), None) is not None for k in ("open","high","low","close")):
                    x["open"],x["high"],x["low"],x["close"] = [safe_float(x.get(k),0.0) for k in ("open","high","low","close")]
                    x["volume"] = safe_float(x.get("volume"),0.0) or 0.0
                    out.append(x)
            out.sort(key=lambda z: str(z.get("timestamp") or z.get("datetime") or z.get("dt") or ""))
            return out

        candles = norm_rows(candles)
        # 1-minute master candles power the sequence engine; 5-minute bars remain
        # authoritative for the existing lifecycle validator and its terminal flags.
        candles_1m = norm_rows(report.get("_chart_candles_1m") or report.get("chart_candles_1m") or [])
        signal_by_id = {
            str(x.get("signal_id") or x.get("id") or ""): x
            for x in (self.signals or []) if isinstance(x, dict)
        }

        # Exact current signal match first; otherwise select the most recent saved
        # timeline and match by immutable ID. Do not silently attach another trade's flags.
        saved = self.candle_evidence if isinstance(self.candle_evidence, dict) else {}
        saved_1m = _load_json_map(CANDLE_1M_TRACK_FILE)
        if not candles_1m and sid:
            candles_1m = norm_rows(saved_1m.get(sid, []))
        saved_candidates = []
        for saved_sid, saved_rows in saved.items():
            rows = norm_rows(saved_rows)
            if rows:
                saved_candidates.append((stamp(rows), str(saved_sid), rows))
        saved_candidates.sort(key=lambda z: z[0])

        if not candles:
            exact = next((x for x in saved_candidates if sid and x[1] == sid), None)
            chosen = exact or (saved_candidates[-1] if saved_candidates else None)
            if chosen:
                _, saved_sid, candles = chosen
                sid = saved_sid
                if saved_sid in signal_by_id:
                    signal = dict(signal_by_id[saved_sid])
                elif not signal:
                    # Keep candle-only analysis available; lifecycle remains explicitly unknown.
                    signal = {"signal_id": saved_sid, "stock": "Saved timeline", "direction": "UNKNOWN"}

        if not signal and sid and sid in signal_by_id:
            signal = dict(signal_by_id[sid])

        # If report provides a signal ID, recover its stored signal even when the
        # candle list came from the report and the transient signal object was lost.
        report_sid = str(report.get("signal_id") or report.get("id") or "")
        if not signal and report_sid in signal_by_id:
            signal = dict(signal_by_id[report_sid])
            sid = report_sid

        # Persist a normalized copy of newly available bars under the matched signal ID.
        if signal and candles:
            sid = str(signal.get("signal_id") or signal.get("id") or sid)
            try:
                rows = build_candle_lifecycle(signal, candles) if signal.get("direction") in ("LONG","SHORT") else []
                if rows and sid:
                    merged = {str(x.get("timestamp") or x.get("dt")):x for x in saved.get(sid,[]) if isinstance(x,dict)}
                    for x in rows:
                        merged[str(x.get("timestamp") or x.get("dt"))] = x
                    self.candle_evidence[sid] = [merged[k] for k in sorted(merged)]
                    _save_candle_evidence(self.candle_evidence)
            except Exception as exc:
                write_crash_log("TRACKER LIFECYCLE REPLAY", exc)

        # Refresh the detailed evidence log from all persisted timelines.
        lines = ["5-MIN CANDLE UNIFIED EVIDENCE", "Stored signal timelines: %d" % len(saved), ""]
        for saved_sid, saved_rows in sorted(saved.items(), key=lambda kv: str((kv[1][-1].get("timestamp") or kv[1][-1].get("dt") or "") if kv[1] else ""), reverse=True):
            if not saved_rows:
                continue
            sig = signal_by_id.get(str(saved_sid), {})
            lines += ["SIGNAL: %s | %s | %s %s | %s" % (
                saved_sid, sig.get("stock","?"), sig.get("direction","?"), sig.get("signal_time","?"), sig.get("signal_date","?")),
                "CANDLES: %d" % len(saved_rows),
                "TIME | O | H | L | C | VOL | ENTRY | T1 | T2 | SL | AMBIG"]
            for x in saved_rows[-30:]:
                lines.append("%s | %.2f | %.2f | %.2f | %.2f | %.0f | %s | %s | %s | %s | %s" % (
                    x.get("timestamp") or x.get("dt") or "", safe_float(x.get("open"),0), safe_float(x.get("high"),0),
                    safe_float(x.get("low"),0), safe_float(x.get("close"),0), safe_float(x.get("volume"),0),
                    "Y" if x.get("entry_triggered") else "N", "Y" if x.get("t1_hit") else "N",
                    "Y" if x.get("t2_hit") else "N", "Y" if x.get("sl_hit") else "N",
                    "Y" if x.get("ambiguous") else "N"))
            lines.append("")

        try:
            if candles:
                direction_known = str(signal.get("direction","UNKNOWN")).upper() in ("LONG","SHORT")
                self.track_stock.text = "[color=#94A3B8]Stock: [/color][b]%s[/b] | [b]%s[/b]" % (
                    escape_markup(signal.get("stock","Saved timeline")), escape_markup(signal.get("direction","UNKNOWN")))
                self.track_time.text = "[color=#94A3B8]Signal Time: %s %s[/color]" % (
                    escape_markup(signal.get("signal_date","—")), escape_markup(signal.get("signal_time","—")))
                self.track_checked.text = "[color=#94A3B8]Completed candles: %d | Last: %s[/color]" % (
                    len(candles), escape_markup(stamp(candles)))
                if hasattr(self.track_chart, "update_chart"):
                    self.track_chart.update_chart(candles, signal, report)
                # Sequence windows use 1-minute completed bars, never the 5-minute display bars.
                seq_source = candles_1m if candles_1m else []
                seq = build_candle_behaviour_intelligence(seq_source, signal.get("direction", "UNKNOWN"))
                ml_seq = predict_hybrid_sequence_models(seq)
                seq_lines = ["SOURCE: UPSTOX 1-MINUTE MASTER OHLCV" if seq_source else "SOURCE: 1-MINUTE EVIDENCE NOT AVAILABLE",
                    "Each horizon is an evidence score, NOT a win probability."]
                for horizon in ("3","5","10"):
                    item = seq.get("engines",{}).get(horizon,{})
                    if item.get("available"):
                        seq_lines.append("%s-CANDLE | %s | score %s/100 | buyers %s%% / sellers %s%% | net %s%% | volume %sx | efficiency %s" % (
                            horizon,item.get("behaviour"),item.get("score"),item.get("buyer_pressure"),item.get("seller_pressure"),
                            item.get("net_return_pct"),item.get("last_volume_ratio","—"),item.get("directional_efficiency")))
                    else:
                        seq_lines.append("%s-CANDLE | %s" % (horizon,item.get("reason","INSUFFICIENT_EVIDENCE")))
                uni=seq.get("unified",{})
                seq_lines += ["", "HYBRID FUSION STATE: %s" % uni.get("state","INSUFFICIENT_EVIDENCE"),
                    "Evidence score: %s | horizon spread: %s | available horizons: %s" % (uni.get("average_evidence_score","—"),uni.get("score_spread","—"),uni.get("available_horizons",0)),
                    "ML MODEL OUTPUTS (AUDITED TRAINED MODELS ONLY):"]
                for model_name in ("3","5","10","unified"):
                    mo=ml_seq.get(model_name,{})
                    if mo.get("available"):
                        seq_lines.append("ML-%s: %s | exp MFE %sR | exp MAE %sR | exp realised %sR" % (
                            model_name.upper(),mo.get("predicted_class"),mo.get("expected_mfe_r","—"),
                            mo.get("expected_mae_r","—"),mo.get("expected_realized_r","—")))
                    else:
                        seq_lines.append("ML-%s: %s" % (model_name.upper(),mo.get("reason","NOT_AVAILABLE")))
                # Visual 3/5/10 evidence cards; values retain fixed, interpretable scales.
                for horizon in ("3", "5", "10"):
                    card = getattr(self, "track_sequence_cards", {}).get(horizon)
                    if card:
                        card.set_item(seq.get("engines", {}).get(horizon, {}))
                uni = seq.get("unified", {})
                self.track_sequence_fusion_label.text=(
                    "[b]HYBRID FUSION:[/b] %s  |  Evidence %.1f/100  |  Spread %.1f  |  Horizons %s/3" % (
                        escape_markup(str(uni.get("state", "INSUFFICIENT_EVIDENCE"))),
                        safe_float(uni.get("average_evidence_score"), 0),
                        safe_float(uni.get("score_spread"), 0),
                        int(safe_float(uni.get("available_horizons"), 0))))
                # Keep verbose ML status in a compact detail area below the bars.
                ml_lines = ["ML MODEL OUTPUTS — AUDITED TRAINED MODELS ONLY"]
                for model_name in ("3", "5", "10", "unified"):
                    mo = ml_seq.get(model_name, {})
                    if mo.get("available"):
                        ml_lines.append("ML-%s: %s | MFE %sR | MAE %sR | Expected R %sR" % (
                            model_name.upper(), mo.get("predicted_class", "—"), mo.get("expected_mfe_r", "—"),
                            mo.get("expected_mae_r", "—"), mo.get("expected_realized_r", "—")))
                    else:
                        ml_lines.append("ML-%s: %s" % (model_name.upper(), mo.get("reason", "NOT_AVAILABLE")))
                self.track_sequence_output.text="\n".join(ml_lines)
                self.track_sequence_label.text="[color=#94A3B8]SEQUENCE SOURCE: [/color][b]%s[/b] | [color=#94A3B8]1M bars: %s[/color]" % (
                    "UPSTOX 1-MIN" if seq_source else "UNAVAILABLE", len(seq_source))
                full_session = classify_full_session_pattern(seq_source)
                self.track_full_session_card.set_item(full_session)
                outcome=_adaptive_outcome_snapshot(signal, saved.get(sid,[]) if sid else [], report, candles_1m or None)
                self.track_outcome_label.text="[color=#94A3B8]ADAPTIVE OUTCOME: [/color][b]%s[/b] | MFE %sR | MAE %sR | Realised %sR" % (
                    escape_markup(str(outcome.get("state","UNKNOWN"))), outcome.get("mfe_r","—"),outcome.get("mae_r","—"),outcome.get("realised_r","PENDING"))
                bi = track_candle_intelligence(signal, candles)
                fmt_level = lambda v: "—" if v is None else ("%.2f" % v)
                pct = lambda v: "—" if v is None else ("%.3f%%" % v)
                for key, value, color in [
                    ("breakout", fmt_level(bi.get("breakout")), THEME["blue"]),
                    ("resistance", fmt_level(bi.get("resistance")), THEME["red"]),
                    ("support", fmt_level(bi.get("support")), THEME["green"]),
                    ("last_close", fmt_level(bi.get("close")), THEME["blue"]),
                    ("breakout_gap", pct(bi.get("breakout_distance_pct")), THEME["orange"]),
                    ("resistance_gap", pct(bi.get("resistance_distance_pct")), THEME["red"]),
                ]:
                    self.track_tiles["levels"][key].update(value, color)
                for key, value, color in [
                    ("volume", str(bi.get("volume_state","UNKNOWN")), THEME["orange"]),
                    ("bull_bear", "BULL %s / BEAR %s" % (bi.get("bull_candles","—"), bi.get("bear_candles","—")), THEME["blue"]),
                    ("body", str(bi.get("body_ratio_pct","—")) + "%", THEME["green"]),
                    ("upper_wick", str(bi.get("upper_wick_ratio_pct","—")) + "%", THEME["red"]),
                    ("lower_wick", str(bi.get("lower_wick_ratio_pct","—")) + "%", THEME["orange"]),
                    ("breakout_state", str(bi.get("breakout_state","UNKNOWN")), THEME["blue"]),
                ]:
                    self.track_tiles["behaviour"][key].update(value, color)

                # Lifecycle remains available to the report/audit pipeline. The
                # Sequence Tracker and Trade Excursion UI cards were intentionally
                # removed in V5.4.14, so do not update their deleted tile widgets here.
                lifecycle_rows = saved.get(sid, []) if sid else []
                latest_lifecycle = lifecycle_rows[-1] if lifecycle_rows else {}
                flags_available = bool(signal.get("direction") in ("LONG","SHORT") and (report or lifecycle_rows))
                lifecycle = ("POST-T1 MANAGEMENT" if report.get("t1_hit") or latest_lifecycle.get("t1_hit") else
                             "POST-ENTRY TRACKING" if report.get("entry_triggered") or latest_lifecycle.get("entry_triggered") else
                             "CANDLE MONITORING — LIFECYCLE UNKNOWN" if not flags_available else "WAITING FOR ENTRY")
                self.track_state_label.text = "[color=#94A3B8]TRADE LIFECYCLE: [/color][b]%s[/b]  |  [color=#94A3B8]Last evidence: %s[/color]" % (
                    escape_markup(lifecycle), escape_markup(stamp(candles)))
                self.candle_state_label.text = "[color=#94A3B8]CANDLE BEHAVIOUR: [/color][b]%s[/b]" % escape_markup(str(bi.get("state","UNKNOWN")))
                self.track_note.text = "[color=#94A3B8][size=10sp]%s[/size][/color]" % escape_markup(str(bi.get("note","Structural estimates, not guaranteed levels.")))
                # Excursion values continue to be calculated by the outcome/report
                # pipeline; no removed TRACK tile is referenced by this renderer.
            else:
                self.track_state_label.text = "[color=#FBBF24]No usable candle evidence found. Check saved timeline and active signal IDs.[/color]"
                self.candle_state_label.text = "[color=#94A3B8]CANDLE BEHAVIOUR: INSUFFICIENT EVIDENCE[/color]"
                for card in getattr(self, "track_sequence_cards", {}).values():
                    card.set_item({"available": False, "reason": "NO 1-MINUTE EVIDENCE"})
                self.track_sequence_fusion_label.text = "[b]HYBRID FUSION:[/b] insufficient evidence"
                self.track_sequence_output.text = "ML models remain unavailable until audited training samples are ready."
                self.track_outcome_label.text = "[color=#94A3B8]ADAPTIVE OUTCOME: EVIDENCE NOT AVAILABLE[/color]"
        except Exception as track_exc:
            write_crash_log("TRACK INTELLIGENCE RENDER", track_exc)
            self.track_state_label.text = "[color=#EF4444]TRACK DATA ERROR — see crash log[/color]"

        rendered = "\n".join(lines) if lines else "No saved candle evidence."
        try:
            self.candle_tracker_output.text = rendered
            width_px = max(1, self.candle_tracker_output.width - dp(24))
            approx_chars_per_line = max(18, int(width_px / dp(7)))
            wrapped_lines = sum(max(1, (len(line) + approx_chars_per_line - 1) // approx_chars_per_line)
                                for line in rendered.splitlines())
            self._track_raw_evidence_height = max(dp(250), dp(wrapped_lines * 18 + 24))
            if getattr(self, "track_timeline_expanded", False):
                self.candle_tracker_output.height = self._track_raw_evidence_height
            else:
                self.candle_tracker_output.height = 0
        except Exception as exc:
            write_crash_log("TRACKER RENDER", exc)
        self.show("candle_tracker")

    def toggle_track_raw_evidence(self):
        """Expand/collapse verbose raw candle timeline without removing audit evidence."""
        self.track_timeline_expanded = not getattr(self, "track_timeline_expanded", False)
        if self.track_timeline_expanded:
            self.candle_tracker_output.disabled = False
            self.candle_tracker_output.opacity = 1
            self.candle_tracker_output.height = getattr(self, "_track_raw_evidence_height", dp(300))
            self.track_raw_evidence_button.text = "HIDE RAW CANDLE EVIDENCE"
        else:
            self.candle_tracker_output.height = 0
            self.candle_tracker_output.opacity = 0
            self.candle_tracker_output.disabled = True
            self.track_raw_evidence_button.text = "VIEW RAW CANDLE EVIDENCE"

    def export_sequence_dataset_ui(self):
        try:
            path=Path(SEQUENCE_DATASET_FILE)
            if not path.exists():
                path.parent.mkdir(parents=True,exist_ok=True)
                import csv as _csv
                cols=["signal_id","symbol","signal_date","signal_time","outcome_label","label_status","mfe_r","mae_r","realized_r","feature_version","label_version"] + [f"s{n}_{k}" for n in (3,5,10) for k in SEQUENCE_FEATURE_KEYS]
                with path.open("w",newline="",encoding="utf-8") as fh: _csv.DictWriter(fh,fieldnames=cols).writeheader()
            where=export_file("signal_doctor_sequence_outcomes.csv",path.read_bytes())
            self.set_output("SEQUENCE OUTCOME CSV EXPORTED\n"+str(where)+"\nAudited final samples are appended after EOD reconciliation.")
        except Exception as exc:
            write_crash_log("SEQUENCE DATASET EXPORT",exc); self.set_output("Sequence CSV export failed: "+friendly_error(exc))

    def train_sequence_models_ui(self):
        self.set_output("Checking audited dataset, class balance, feature coverage and local backend integrity…")
        def worker():
            try:
                diag=sequence_dataset_diagnostics(SEQUENCE_DATASET_FILE)
                health=backend_health()
                result=train_hybrid_sequence_models(SEQUENCE_DATASET_FILE) if diag.get("train_eligible") else {"trained":False,"samples":diag.get("audited_signals",0),"reason":diag.get("reason")}
                lines=["HYBRID SEQUENCE ML — BACKEND DIAGNOSTICS",
                    f"Dataset rows: {diag.get('raw_rows',0)} | Unique audited signals: {diag.get('audited_signals',0)}",
                    "Outcome classes: "+(str(diag.get("class_counts") or "NONE")),
                    f"Pending rows: {diag.get('pending_rows',0)} | Conflicts: {diag.get('conflicting_signal_ids',0)} | Empty features: {diag.get('feature_empty_signals',0)}",
                    "Recent rejection reasons: "+(str(diag.get("rejection_counts") or "None recorded")),
                    "Local DB: "+("OK" if health.get("ok") else "ERROR")+" | "+str(health.get("counts",{})),""]
                if result.get("trained"):
                    lines += ["MODEL TRAINING COMPLETE",f"Samples: {result.get('samples')} | Train: {result.get('training_signals')} | Test: {result.get('test_signals')}",
                        "Class counts: "+str(result.get("class_counts")),"Balanced accuracy: "+str(result.get("balanced_accuracy")),
                        "Research-only models; not automatic trade instructions."]
                else:
                    lines += ["MODEL NOT PROMOTED",str(result.get("reason")),"No model was promoted; existing model files were left unchanged."]
                msg="\n".join(lines)
                Clock.schedule_once(lambda *_: self.set_output(msg),0)
            except Exception as exc:
                write_crash_log("SEQUENCE ML TRAIN",exc)
                Clock.schedule_once(lambda *_: self.set_output("Hybrid ML diagnostics failed safely: "+friendly_error(exc)),0)
        self.run_background(worker,silent=True)

    def build_setup_history(self):
        screen = Screen(name="setup_history")
        c = self.content()
        panel = RoundedPanel(orientation="vertical", spacing=dp(6), padding=dp(8), size_hint_y=None,
                           bg="#131823", border="#1E293B")
        panel.bind(minimum_height=panel.setter("height"))
        panel.add_widget(section_header("HISTORICAL SETUP PERFORMANCE", THEME["purple"]))
        intro = AutoHeightLabel(min_height=56, text="Counts historical occurrences and outcomes from the trade journal. Current grouping is SYMBOL + DIRECTION proxy, not exact setup matching.", font_size="11sp")
        panel.add_widget(intro)
        panel.add_widget(self.button("REFRESH HISTORICAL STATS", self.refresh_setup_history, "#4C1D95", network=False))
        self.setup_history_output = AutoHeightLabel(min_height=180, text="Tap REFRESH to analyse journal history.", font_size="11sp")
        panel.add_widget(self.setup_history_output)
        c.add_widget(panel)
        screen.add_widget(self.scroll(c))
        return screen

    def refresh_setup_history(self):
        data = setup_history_analytics(JOURNAL_FILE)
        lines = ["HISTORICAL SETUP PERFORMANCE", "Grouping: SYMBOL + DIRECTION (proxy; not exact setup fingerprint)", ""]
        if not data.get("groups"):
            lines.append(data.get("note", "No historical journal records."))
        for g in data.get("groups", []):
            lines += [f"{g['symbol']} • {g['direction']}",
                      f"Occurrences: {g['count']} | Resolved: {g['resolved']} | Wins: {g['wins']} | Losses: {g['losses']} | Breakeven: {g['scratch']}",
                      f"Win rate: {g['win_pct'] if g['win_pct'] is not None else '—'}% | Loss rate: {g['loss_pct'] if g['loss_pct'] is not None else '—'}% | Expectancy: {g['expectancy_r'] if g['expectancy_r'] is not None else '—'} R",
                      f"T1 hit: {g['t1']} ({g['t1_pct']}%) | T2 hit: {g['t2']} ({g['t2_pct']}%) | SL hit: {g['sl']} ({g['sl_pct']}%)",
                      f"Partial T1: {g.get('partial_t1', 0)} | Invalidated before entry: {g.get('invalidated', 0)}",
                      f"Never triggered: {g.get('no_entry', 0)} | Unresolved at close: {g.get('unresolved_close', 0)}",
                      f"Pending audit: {g['open']} | Ambiguous: {g['ambiguous']}", "—" * 28]
        lines += [data.get("note", ""), "Percentages are journal-derived. No predictive probability is claimed."]
        self.setup_history_output.text = "\n".join(lines)

    def build_ml_intelligence(self):
        screen = Screen(name="ml_intelligence")
        c = self.content()
        panel = RoundedPanel(orientation="vertical", spacing=dp(6), padding=dp(8), size_hint_y=None, bg="#131823", border="#1E293B")
        panel.bind(minimum_height=panel.setter("height"))
        panel.add_widget(section_header("ML BEHAVIOUR INTELLIGENCE — V5.4.1", THEME["purple"]))
        panel.add_widget(AutoHeightLabel(min_height=54, text="ML learns only from audited outcomes. Pending signals, interim T1/T2/SL flags and future lifecycle fields are excluded from predictive inputs.", font_size="11sp"))
        detected_csv = ml_resolve_dataset_path()
        default_csv = str(detected_csv or (BASE_DIR / "signal_doctor_ml_candle_training.csv"))
        self.ml_dataset_path_input = self.text_input(text=default_csv, size_hint_y=None, height=dp(44), font_size="10sp")
        panel.add_widget(self.ml_dataset_path_input)
        panel.add_widget(self.button("BROWSE CSV FILE", self.ml_browse_dataset_ui, "#334155", small=True))
        panel.add_widget(self.button("AUDIT TRAINING DATASET", self.ml_audit_dataset_ui, "#1E3A8A"))
        panel.add_widget(self.button("TRAIN ML MODEL (SAFE GATES)", self.ml_train_dataset_ui, "#064E3B"))
        self.ml_status_output = AutoHeightLabel(min_height=220, text="No dataset audit run yet. Copy the candle training CSV into the app data folder or enter its path above.", font_size="11sp")
        panel.add_widget(self.ml_status_output)
        c.add_widget(panel)
        screen.add_widget(self.scroll(c))
        return screen

    def ml_browse_dataset_ui(self):
        """Let the user select the CSV from Android shared storage when permitted."""
        start = "/storage/emulated/0"
        try:
            if not Path(start).is_dir():
                start = str(BASE_DIR)
        except Exception:
            start = str(BASE_DIR)
        chooser = FileChooserListView(path=start, filters=["*.csv"], multiselect=False)
        layout = BoxLayout(orientation="vertical", spacing=dp(6), padding=dp(6))
        layout.add_widget(chooser)
        actions = BoxLayout(size_hint_y=None, height=dp(44), spacing=dp(6))
        popup = Popup(title="Select candle training CSV", content=layout, size_hint=(0.95, 0.90))
        def choose(*_):
            if chooser.selection:
                self.ml_dataset_path_input.text = chooser.selection[0]
                popup.dismiss()
        actions.add_widget(self.button("CANCEL", popup.dismiss, "#475569", small=True))
        actions.add_widget(self.button("SELECT CSV", choose, "#1E3A8A", small=True))
        layout.add_widget(actions)
        popup.open()

    def ml_audit_dataset_ui(self):
        entered = (self.ml_dataset_path_input.text or "").strip()
        resolved = ml_resolve_dataset_path(entered)
        if resolved is None:
            self.ml_status_output.text = ("ML DATASET AUDIT\nCSV not found. Copy signal_doctor_ml_candle_training.csv into "
                + str(BASE_DIR) + " or /storage/emulated/0/Download, or use BROWSE CSV FILE.\n"
                + "Check Android storage permission if the file chooser cannot open shared storage.")
            return
        path = str(resolved)
        self.ml_dataset_path_input.text = path
        result = ml_audit_dataset(path)
        if not result.get("ok"):
            self.ml_status_output.text = "ML DATASET AUDIT\n" + result.get("reason", "Dataset audit failed")
            return
        lines = ["ML DATASET AUDIT", f"Rows: {result['rows']} | Signals: {result['signals']}",
                 f"Audited rows: {result['audited_rows']} | Pending rows: {result['pending_rows']}",
                 f"Audited independent signals: {result['audited_signals']}",
                 "Outcome classes: " + (str(result['class_counts']) if result['class_counts'] else "NONE"),
                 "Directions: " + str(result['directions']),
                 f"Inconsistent signal labels: {result['inconsistent_signal_labels']}",
                 "TRAINING: " + ("ELIGIBLE" if result['train_eligible'] else "BLOCKED"), result['reason'],
                 "Predictive features: " + ", ".join(ML_FEATURE_COLUMNS),
                 "Excluded leakage fields: " + ", ".join(sorted(ML_FORBIDDEN_FEATURES))]
        self.ml_status_output.text = "\n".join(lines)

    def ml_train_dataset_ui(self):
        entered = (self.ml_dataset_path_input.text or "").strip()
        resolved = ml_resolve_dataset_path(entered)
        if resolved is None:
            self.ml_status_output.text = ("ML TRAINING RESULT\nStatus: NOT TRAINED\nCSV not found. "
                "Copy the training CSV into the app data folder or /storage/emulated/0/Download, "
                "or select it using BROWSE CSV FILE.")
            return
        path = str(resolved)
        self.ml_dataset_path_input.text = path
        result = ml_train_dataset(path)
        lines = ["ML TRAINING RESULT", "Status: " + ("TRAINED" if result.get("trained") else "NOT TRAINED"),
                 result.get("reason", ""), f"Audited signals: {result.get('audited_signals', 0)}",
                 "Outcome classes: " + str(result.get("class_counts", {}))]
        if result.get("trained"):
            lines += [f"Group test balanced accuracy: {result.get('test_balanced_accuracy')}",
                      f"Training signals: {result.get('training_signal_count')} | Test signals: {result.get('test_signal_count')}",
                      "Model: " + result.get("model_path", "")]
        lines.append("No automatic trade execution is connected to ML output.")
        self.ml_status_output.text = "\n".join(x for x in lines if x is not None)

    def build_more(self):
        screen = Screen(name="more")
        c = self.content()

        token = RoundedPanel(orientation="vertical", spacing=dp(7), padding=dp(10),
                             size_hint_y=None, height=dp(164), bg="#111827", border="#263244")
        token.add_widget(section_header("UPSTOX ACCESS TOKEN", THEME["green"]))
        self.token_input = self.text_input(hint_text="Paste Upstox token (masked)", password=True,
                                           password_mask="•", size_hint_y=None,
                                           height=dp(44), font_size="12sp")
        token.add_widget(self.token_input)
        self.token_status = LeftLabel(
            text="[color=#94A3B8]Token is stored separately for each signed-in account.[/color]",
            size_hint_y=None, height=dp(18))
        token.add_widget(self.token_status)
        tg = GridLayout(cols=3, spacing=dp(5), size_hint_y=None, height=dp(40))
        tg.add_widget(self.button("PASTE", self.paste_token, "#1E3A8A", small=True))
        tg.add_widget(self.button("SAVE", self.save_token, "#064E3B", small=True))
        tg.add_widget(self.button("LOAD", self.load_token, "#1E3A8A", small=True))
        token.add_widget(tg)
        c.add_widget(token)

        # Firebase authentication is handled by the dedicated startup login screen.
        # Keep compatibility aliases for existing handlers without rendering duplicate controls.
        self.firebase_email_input = self.login_email_input
        self.firebase_password_input = self.login_password_input
        self.firebase_status = LeftLabel(
            text="[color=#94A3B8]Firebase authentication is managed from the secure sign-in screen.[/color]",
            size_hint_y=None, height=dp(1)
        )


        manage = RoundedPanel(orientation="vertical", spacing=dp(5), padding=dp(8),
                              size_hint_y=None, height=dp(16 + 26 + 2 * 42 + 2 * 5))
        manage.add_widget(section_header("SIGNALS & RISK", THEME["blue"]))
        row1 = BoxLayout(orientation="horizontal", spacing=dp(5), size_hint_y=None, height=dp(42))
        row1.add_widget(LeftLabel(text="[color=#94A3B8][size=11sp]Signal #[/size][/color]",
                                  size_hint_x=None, width=dp(55)))
        self.idx_input = self.text_input(hint_text="1", input_filter="int",
                                         size_hint_x=None, width=dp(50))
        row1.add_widget(self.idx_input)
        row1.add_widget(self.button("LOAD", self.load_signal_to_form, "#1E3A8A", small=True))
        row1.add_widget(self.button("REMOVE", self.remove_signal, "#7F1D1D", small=True))
        manage.add_widget(row1)
        row2 = BoxLayout(orientation="horizontal", spacing=dp(5), size_hint_y=None, height=dp(42))
        row2.add_widget(LeftLabel(text="[color=#94A3B8][size=11sp]Risk Rs[/size][/color]",
                                  size_hint_x=None, width=dp(55)))
        risk = self.settings.get("risk_per_trade", 0.0)
        self.risk_input = self.text_input(hint_text="1000", input_filter="float",
                                          text=(f"{risk:g}" if risk else ""),
                                          size_hint_x=None, width=dp(85))
        row2.add_widget(self.risk_input)
        row2.add_widget(self.button("SAVE RISK", self.save_risk, "#064E3B", small=True))
        manage.add_widget(row2)
        c.add_widget(manage)

        menu = RoundedPanel(orientation="vertical", spacing=dp(5), padding=dp(8),
                            size_hint_y=None, height=dp(16 + 26 + 8 * 44 + 7 * 5 + 5))
        menu.add_widget(section_header("TERMINAL ACTIONS", THEME["purple"]))
        g = GridLayout(cols=2, spacing=dp(5), size_hint_y=None, height=dp(8 * 44 + 7 * 5))
        g.add_widget(self.button("REFRESH ALL", self.refresh_all, "#1E3A8A", network=True))
        g.add_widget(self.button("VIEW SIGNALS", self.view_signals, "#1E3A8A"))
        g.add_widget(self.button("AUTO START", self.auto_start, "#064E3B"))
        g.add_widget(self.button("AUTO STOP", self.auto_stop, "#7F1D1D"))
        g.add_widget(self.button("EXPORT JOURNAL", self.export_journal, "#4C1D95"))
        g.add_widget(self.button("COPY JOURNAL", self.copy_journal, "#4C1D95"))
        g.add_widget(self.button("COPY REPORT", self.copy_report, "#1E293B"))
        g.add_widget(self.button("CLEAR FORM", self.clear_form, "#1E293B"))
        g.add_widget(self.button("CLEAR SIGNALS", self.clear_signals, "#7F1D1D"))
        self.policy_button = self.button(
            f"STOP: {self.settings['post_t1_policy']}", self.cycle_policy, "#4C1D95", small=True)
        g.add_widget(self.policy_button)
        g.add_widget(self.button("COPY SUMMARY", self.copy_summary, "#1E293B"))
        g.add_widget(self.button("SHOW REPORT", self.show_report, "#1E293B"))
        g.add_widget(self.button("V3.0 INTELLIGENCE", self.show_intelligence, "#4C1D95"))
        g.add_widget(self.button("JOURNAL ANALYTICS", self.show_journal_analytics, "#4C1D95"))
        g.add_widget(self.button("ML TRAINING & DATASET", lambda: self.show("ml_intelligence"), "#4C1D95", small=True))
        menu.add_widget(g)
        c.add_widget(menu)
        screen.add_widget(self.scroll(c))
        return screen

    def _active_watchlist_rows(self):
        """Rank up to 500 non-finalized signals by evidence-backed live R.

        Triggered positions use mark-to-market R from last validated CMP.
        Not-triggered setups remain visible but are placed after triggered positions;
        missing data is never converted into a zero/negative performance score.
        """
        rows = []
        terminal_states = {"CANCELLED", "REJECTED", "EXPIRED", "ARCHIVED", "DELETED"}
        for signal in (self.signals or []):
            if not isinstance(signal, dict) or lifecycle_finalized(signal):
                continue
            status = str(signal.get("status", "ACTIVE") or "ACTIVE").upper()
            setup_state = str(signal.get("setup_state", "") or "").upper()
            tracking_state = str(signal.get("tracking_state", "") or "").upper()
            session_state = str(signal.get("session_state", "") or "").upper()
            if (status in terminal_states or status == "AUDIT_PENDING" or
                    setup_state == "SETUP_INVALIDATED_BEFORE_ENTRY" or
                    tracking_state == "STOPPED_SESSION_END" or session_state == "CLOSED"):
                continue
            direction = str(signal.get("direction", "")).upper()
            entry = safe_float(signal.get("entry"), None)
            sl = safe_float(signal.get("sl"), None)
            cmpv = safe_float(signal.get("last_cmp"), None)
            risk = abs(entry - sl) if entry is not None and sl is not None else 0.0
            triggered = str(signal.get("execution_state", "")).upper() == "TRIGGERED"
            perf_r = None
            if triggered and risk > 0 and cmpv is not None and entry is not None:
                move = (cmpv - entry) if direction == "LONG" else (entry - cmpv)
                perf_r = move / risk
            rows.append({"signal": signal, "triggered": triggered, "perf_r": perf_r,
                         "rankable": perf_r is not None})
        # Comparable, measured R first; pending-entry/unavailable evidence last.
        rows.sort(key=lambda x: (x["rankable"], x["perf_r"] if x["perf_r"] is not None else float("-inf")), reverse=True)
        return rows[:500]

    def build_active_watchlist(self):
        screen = Screen(name="active_watchlist")
        c = self.content()
        panel = RoundedPanel(orientation="vertical", spacing=dp(6), padding=dp(9),
                             size_hint_y=None, height=dp(142), bg="#131823", border="#1E293B")
        panel.add_widget(section_header("ACTIVE SIGNAL PERFORMANCE WATCHLIST", THEME["green"]))
        self.active_watchlist_summary = LeftLabel(
            text="[color=#94A3B8]Up to 500 active signals • ranked by measured live R[/color]",
            size_hint_y=None, height=dp(38))
        panel.add_widget(self.active_watchlist_summary)
        panel.add_widget(self.button("REFRESH PERFORMANCE RANKING", self.refresh_active_watchlist, "#166534", small=True))
        c.add_widget(panel)
        self.active_watchlist_list = BoxLayout(orientation="vertical", spacing=dp(5),
                                               size_hint_y=None)
        self.active_watchlist_list.bind(minimum_height=self.active_watchlist_list.setter("height"))
        c.add_widget(self.active_watchlist_list)
        screen.add_widget(self.scroll(c))
        return screen

    def refresh_active_watchlist(self):
        if not hasattr(self, "active_watchlist_list"):
            return
        self.active_watchlist_list.clear_widgets()
        rows = self._active_watchlist_rows()
        triggered_count = sum(1 for x in rows if x["triggered"])
        ranked_count = sum(1 for x in rows if x["rankable"])
        self.active_watchlist_summary.text = (
            f"[b]{len(rows)}/500[/b] active signals  •  {triggered_count} entry triggered  •  "
            f"{ranked_count} performance-ranked\n[color=#94A3B8]Sort: highest measured live R to lowest; pending/unavailable evidence follows[/color]")
        if not rows:
            self.active_watchlist_list.add_widget(LeftLabel(
                text="No active signals found. Validate or import signals to populate this list.",
                size_hint_y=None, height=dp(52)))
            return
        for rank, item in enumerate(rows, 1):
            sig = item["signal"]
            symbol = str(sig.get("stock", sig.get("symbol", "UNKNOWN")))
            direction = str(sig.get("direction", "—")).upper()
            quality = sig.get("technical_quality") if isinstance(sig.get("technical_quality"), dict) else {}
            grade = str(sig.get("grade") or quality.get("grade") or "—")
            perf = item["perf_r"]
            if perf is None:
                perf_text = "PENDING — no comparable live R"
                accent = THEME["orange"]
            else:
                perf_text = f"{perf:+.2f}R live"
                accent = THEME["green"] if perf >= 0 else THEME["red"]
            state = "ENTRY TRIGGERED" if item["triggered"] else "WAITING / EVIDENCE PENDING"
            stamp = f"{sig.get('signal_date','')} {sig.get('signal_time','')}".strip()
            card = RoundedPanel(orientation="vertical", spacing=dp(3), padding=dp(7),
                                size_hint_y=None, height=dp(88), bg="#111827", border="#263244")
            card.add_widget(LeftLabel(
                text=f"[b]#{rank}  {symbol}  •  {direction}[/b]     [color=#94A3B8]{grade}[/color]",
                size_hint_y=None, height=dp(22)))
            card.add_widget(LeftLabel(text=f"[color={accent}][b]{perf_text}[/b][/color]   •   {state}",
                                      size_hint_y=None, height=dp(21)))
            card.add_widget(LeftLabel(
                text=f"CMP {sig.get('last_cmp','—')}  |  Entry {sig.get('entry','—')}  |  {stamp}",
                size_hint_y=None, height=dp(20)))
            self.active_watchlist_list.add_widget(card)

    def build_admin(self):
        screen = Screen(name="admin")
        c = self.content()
        panel = RoundedPanel(orientation="vertical", spacing=dp(8), padding=dp(10), size_hint_y=None, height=dp(240))
        panel.add_widget(section_header("OWNER ADMIN • TESTING", THEME["purple"]))
        self.admin_summary = LeftLabel(text="[color=#FBBF24]Owner verification required. Sign in through the secure Firebase login screen with the configured owner account.[/color]", size_hint_y=None, height=dp(80))
        panel.add_widget(self.admin_summary)
        panel.add_widget(self.button("REFRESH SECURE OVERVIEW", self.admin_refresh, "#4C1D95", network=True))
        panel.add_widget(self.button("SIGN OUT", self.firebase_logout, "#7F1D1D", small=True))
        c.add_widget(panel)
        note = RoundedPanel(orientation="vertical", padding=dp(9), size_hint_y=None, height=dp(110))
        note.add_widget(LeftLabel(text="[color=#94A3B8]Admin access is verified by the trusted Firebase backend on every request. This tab does not expose user journals, Upstox credentials, or private signal payloads.[/color]"))
        c.add_widget(note)
        screen.add_widget(self.scroll(c))
        return screen

    def _admin_role_check(self):
        try:
            data = self.firebase.admin_overview()
            def ok(_dt):
                if hasattr(self, "admin_nav_button"):
                    self.admin_nav_button.disabled = False
                    self.admin_nav_button.opacity = 1
                self.admin_summary.text = ("[color=#10B981]OWNER VERIFIED • TESTING BACKEND[/color]\n" +
                    f"Auth users: {data.get('userCount', 0)} | Verified: {data.get('verifiedUsers', 0)} | Disabled: {data.get('disabledUsers', 0)}\n" +
                    "Role: OWNER")
            Clock.schedule_once(ok, 0)
        except Exception as exc:
            def denied(_dt):
                if hasattr(self, "admin_nav_button"):
                    self.admin_nav_button.disabled = True
                    self.admin_nav_button.opacity = 0
                self.admin_summary.text = "[color=#FBBF24]No owner access: " + str(exc).replace("[", "(").replace("]", ")") + "[/color]"
                if self.sm.current == "admin": self.show("more")
            Clock.schedule_once(denied, 0)

    def admin_refresh(self):
        self.admin_summary.text = "[color=#94A3B8]Verifying owner role with backend…[/color]"
        threading.Thread(target=self._admin_role_check, daemon=True).start()

    # ---------------- Firebase Auth / Cloud UI handlers ----------------
    def firebase_vault_save(self):
        # Source-defined configuration takes precedence; otherwise retain vault-loaded values.
        project_id = FIREBASE_PROJECT_ID.strip() or self.settings.get("firebase_project_id", "")
        api_key = FIREBASE_WEB_API_KEY.strip() or self.settings.get("firebase_api_key", "")
        if not project_id or not api_key:
            self.firebase_status.text = "[color=#FBBF24]Firebase config missing. Set source constants or restore encrypted vault.[/color]"; return
        try:
            save_credential_vault({"firebase_project_id": project_id, "firebase_api_key": api_key})
            self.settings["firebase_project_id"] = project_id
            self.settings["firebase_api_key"] = api_key
            save_settings(self.settings)
            if not getattr(self, "firebase", None):
                self.firebase = FirebaseCloud(api_key, project_id)
            else:
                self.firebase.api_key = api_key
                self.firebase.project_id = project_id
            self.firebase_status.text = "[color=#10B981]Firebase configuration loaded from program/vault.[/color]"
        except Exception as exc:
            self.firebase_status.text = f"[color=#F87171]Vault save failed: {escape_markup(str(exc))}[/color]"

    def _firebase_save_config(self):
        # Firebase secrets/config are program-defined or loaded from the encrypted vault; no UI fields.
        if FIREBASE_PROJECT_ID.strip() and FIREBASE_WEB_API_KEY.strip():
            self.settings["firebase_project_id"] = FIREBASE_PROJECT_ID.strip()
            self.settings["firebase_api_key"] = FIREBASE_WEB_API_KEY.strip()
            try:
                save_credential_vault({"firebase_project_id": self.settings["firebase_project_id"],
                                     "firebase_api_key": self.settings["firebase_api_key"]})
            except Exception: pass
        api_key = self.settings.get("firebase_api_key", "")
        project_id = self.settings.get("firebase_project_id", "")
        if not getattr(self, "firebase", None):
            self.firebase = FirebaseCloud(api_key, project_id)
        else:
            self.firebase.api_key = api_key
            self.firebase.project_id = project_id

    def _firebase_async(self, label, fn, on_success=None):
        if getattr(self, "_firebase_operation_busy", False):
            self._auth_status("Another Firebase operation is still running. Please wait.", "#FBBF24")
            return
        self._firebase_operation_busy = True
        self._auth_status(label + "…", "#FBBF24")
        def worker():
            try:
                result = fn()
                def complete(_dt):
                    self._firebase_operation_busy = False
                    if on_success: on_success(result)
                    else: self._auth_status(label + " successful", "#10B981")
                Clock.schedule_once(complete, 0)
            except Exception as exc:
                message = str(exc).replace("[", "(").replace("]", ")")
                def failed(_dt):
                    self._firebase_operation_busy = False
                    self._auth_status(label + " failed: " + message, "#F87171")
                Clock.schedule_once(failed, 0)
        threading.Thread(target=worker, daemon=True).start()

    def firebase_signup(self):
        self._firebase_save_config()
        email, password = self.firebase_email_input.text.strip(), self.firebase_password_input.text
        if not email or len(password) < 6:
            self.firebase_status.text = "[color=#F87171]Enter email and password (minimum 6 characters).[/color]"; return
        self._firebase_async("Account creation", lambda: self.firebase.signup(email, password), self._auth_success)

    def firebase_login(self):
        self._firebase_save_config()
        email, password = self.firebase_email_input.text.strip(), self.firebase_password_input.text
        if not email or not password:
            self._auth_status("Enter email and password.", "#F87171"); return
        self._firebase_async("Login", lambda: self.firebase.login(email,password), self._auth_success)

    def firebase_backup(self):
        if not self.firebase.is_authenticated or USER_DATA_DIR is None:
            self._auth_status("Sign in before backing up account data.", "#F87171"); return
        self._firebase_save_config()
        self._firebase_async("Cloud backup", lambda: self.firebase.cloud_backup(self.signals, self.settings))

    def firebase_restore(self):
        if not self.firebase.is_authenticated or USER_DATA_DIR is None:
            self._auth_status("Sign in before restoring account data.", "#F87171"); return
        self._firebase_save_config()
        def restore():
            data = self.firebase.cloud_restore()
            signals = data.get("signals", [])
            if not isinstance(signals, list): raise RuntimeError("Cloud backup format invalid; local data unchanged.")
            # Validate cloud payload before replacing local journal.
            clean = [x for x in signals if isinstance(x, dict) and valid_record(x)]
            if len(clean) != len(signals): raise RuntimeError("Restore blocked: cloud payload contains invalid records.")
            Storage.save_signals(clean)
            self.signals = clean
            return clean
        self._firebase_async("Cloud restore", restore, lambda _r: setattr(self.firebase_status, "text", f"[color=#10B981]Restored {len(self.signals)} signals[/color]"))

    def firebase_reset_password(self):
        self._firebase_save_config()
        email = self.firebase_email_input.text.strip()
        if not email: self.firebase_status.text = "[color=#F87171]Enter account email.[/color]"; return
        self._firebase_async("Password reset email", lambda: self.firebase.reset_password(email))

    def firebase_logout(self):
        if getattr(self, "busy", False) or getattr(self, "_firebase_operation_busy", False):
            self._auth_status("Wait for the active operation to finish before signing out.", "#FBBF24")
            return
        self.firebase.logout()
        self.signals = []
        self.candle_evidence = {}
        self.pending_signal = None
        self.latest_report_text = ""
        self.latest_summary_text = ""
        self._last_structured_report = None
        self._last_report_signal_key = None
        self._reset_account_ui()
        if hasattr(self, "token_input"):
            self.token_input.text = ""
        if hasattr(self, "token_status"):
            self.token_status.text = "[color=#94A3B8]Sign in to access this account's token vault.[/color]"
        if hasattr(self, "admin_nav_button"):
            self.admin_nav_button.disabled = True
            self.admin_nav_button.opacity = 0
        self._auth_status("Logged out. Sign in to reopen Signal Doctor Pro.", "#94A3B8")
        if hasattr(self, "root_sm"):
            self.root_sm.current = "auth"
        if hasattr(self, "sm") and self.sm.current == "admin":
            self.sm.current = "main"

    # =============================================================
    # SCANNER PRO V8 — AUTO-ANALYTICS TAB (uses Signal Doctor inputs)
    # =============================================================
    def build_scanner(self):
        # V8 report-style UI: compact executive decision, KPI tiles, evidence charts,
        # and readable technical detail. Analysis logic is intentionally unchanged.
        screen = Screen(name="scanner")
        c = self.content()

        # Report header / linked signal identity
        header = RoundedPanel(orientation="vertical", spacing=dp(4), padding=dp(9),
                            size_hint_y=None, height=dp(112), bg="#131823", border="#1E293B")
        header.add_widget(section_header("V8.5 • ENGINE ANALYTICS & UNIFIED DECISION REPORT", THEME["purple"]))
        self.scanner_v8_title = LeftLabel(
            text="[color=#94A3B8]Waiting for validated Signal Doctor report[/color]",
            size_hint_y=None, height=dp(38))
        header.add_widget(self.scanner_v8_title)
        refresh_row = BoxLayout(orientation="horizontal", size_hint_y=None, height=dp(42), spacing=dp(5))
        refresh_row.add_widget(self.button("REFRESH ANALYSIS", self.refresh_scanner_v8, "#4C1D95", small=True))
        refresh_row.add_widget(self.button("FULL V8 REPORT", lambda: self.show("v8report"), "#1E3A8A", small=True))
        c.add_widget(header)
        c.add_widget(refresh_row)

        # Executive verdict card, similar to the Report tab's summary panel
        decision_card = RoundedPanel(orientation="vertical", spacing=dp(5), padding=dp(9),
                                   size_hint_y=None, height=dp(112), bg="#111827", border="#263244")
        decision_card.add_widget(section_header("UNIFIED TRADE DECISION", THEME["orange"]))
        self.scanner_v8_decision_label = LeftLabel(
            text="[color=#CBD5E1][b]WAITING FOR ANALYSIS[/b][/color]", size_hint_y=None, height=dp(34))
        self.scanner_v8_opportunity_label = LeftLabel(
            text="[color=#94A3B8]Unified decision score: —/100 • heuristic, not probability[/color]", size_hint_y=None, height=dp(24))
        decision_card.add_widget(self.scanner_v8_decision_label)
        decision_card.add_widget(self.scanner_v8_opportunity_label)
        c.add_widget(decision_card)


        # Main directional evidence card
        self.scanner_v8_direction_pie = DirectionPieChart(size_hint_y=None, height=dp(146))
        direction_card = RoundedPanel(orientation="vertical", spacing=dp(3), padding=dp(7),
                                    size_hint_y=None, height=dp(190), bg="#111827", border="#263244")
        direction_card.add_widget(section_header("DIRECTION STRENGTH • BULL / BEAR / MIXED", THEME["green"]))
        direction_card.add_widget(self.scanner_v8_direction_pie)
        c.add_widget(direction_card)

        # MTF and setup cards, with matched heights/spacing like report cards
        charts_grid = GridLayout(cols=2, spacing=dp(5), size_hint_y=None, height=dp(206))
        self.scanner_v8_mtf_pie = DirectionPieChart(size_hint_y=None, height=dp(170))
        self.scanner_v8_pattern_pie = DirectionPieChart(size_hint_y=None, height=dp(170))
        for title, chart, accent in (
            ("MTF ALIGNMENT • 1H/15M/5M", self.scanner_v8_mtf_pie, THEME["blue"]),
            ("BREAKOUT / RETEST", self.scanner_v8_pattern_pie, THEME["orange"]),
        ):
            card = RoundedPanel(orientation="vertical", spacing=dp(3), padding=dp(6),
                               size_hint_y=None, height=dp(198), bg="#111827", border="#263244")
            card.add_widget(section_header(title, accent))
            card.add_widget(chart)
            charts_grid.add_widget(card)
        c.add_widget(charts_grid)


        # Score tiles in a report-like KPI grid
        score_grid = GridLayout(cols=2, spacing=dp(5), size_hint_y=None, height=dp(146))
        self.scanner_v8_score_labels = {}
        for key, title, accent in (("trend", "TREND STRENGTH", THEME["green"]),
                                   ("momentum", "MOMENTUM", THEME["blue"]),
                                   ("entry", "ENTRY READINESS", THEME["orange"]),
                                   ("risk", "RISK SCORE", THEME["purple"])):
            card = RoundedPanel(orientation="vertical", spacing=dp(4), padding=dp(8),
                               size_hint_y=None, height=dp(70), bg="#111827", border="#263244")
            card.add_widget(section_header(title, accent))
            value_label = LeftLabel(text="[color=#CBD5E1][b]— / 100[/b][/color]", size_hint_y=None, height=dp(30))
            self.scanner_v8_score_labels[key] = value_label
            card.add_widget(value_label)
            score_grid.add_widget(card)
        c.add_widget(score_grid)


        # Key insights and full technical report are separate, expandable-height panels
        self.scanner_v8_insights = AutoHeightLabel(min_height=dp(100),
            text="V8 insights will appear after the first validation.", font_size="12sp")
        insights_panel = RoundedPanel(orientation="vertical", spacing=dp(5), padding=dp(9),
                                    size_hint_y=None, bg="#111827", border="#263244")
        insights_panel.bind(minimum_height=insights_panel.setter("height"))
        insights_panel.add_widget(section_header("KEY INSIGHTS & DECISION REASONS", THEME["purple"]))
        insights_panel.add_widget(self.scanner_v8_insights)
        # These report cards are now displayed on the dedicated V8 REPORT tab.
        self.scanner_v8_output = AutoHeightLabel(min_height=dp(170),
            text="Detailed evidence will appear after validation.", font_size="12sp")
        result_panel = RoundedPanel(orientation="vertical", spacing=dp(5), padding=dp(9),
                                   size_hint_y=None, bg="#111827", border="#263244")
        result_panel.bind(minimum_height=result_panel.setter("height"))
        result_panel.add_widget(section_header("TECHNICAL DETAIL • DATA • CONFLICTS", THEME["orange"]))
        result_panel.add_widget(self.scanner_v8_output)
        # Keep the V8 dashboard compact; long-form text moved to V8 REPORT.
        screen.add_widget(self.scroll(c))
        return screen


    def build_v8_report(self):
        """Dedicated tab for the two long V8 report cards; independent scrolling."""
        screen = Screen(name="v8report")
        c = self.content()
        header = RoundedPanel(orientation="vertical", spacing=dp(4), padding=dp(9),
                            size_hint_y=None, height=dp(92), bg="#131823", border="#1E293B")
        header.add_widget(section_header("V8.5 • ENGINE ANALYTICS & UNIFIED DECISION REPORT", THEME["purple"]))
        self.v8_report_identity = LeftLabel(text="[color=#94A3B8]Awaiting latest validated signal[/color]",
                                           size_hint_y=None, height=dp(32))
        header.add_widget(self.v8_report_identity)
        c.add_widget(header)
        back_row = GridLayout(cols=2, spacing=dp(5), size_hint_y=None, height=dp(42))
        back_row.add_widget(self.button("BACK TO INTELLIGENCE", lambda: self.show("scanner"), "#1E3A8A", small=True))
        back_row.add_widget(self.button("REFRESH V8 ANALYSIS", self.refresh_scanner_v8, "#4C1D95", small=True))
        c.add_widget(back_row)

        self.v8_report_insights = AutoHeightLabel(min_height=dp(120),
            text="Unified decision and engine analytics appear after validation.", font_size="12sp")
        insights_panel = RoundedPanel(orientation="vertical", spacing=dp(5), padding=dp(9),
                                    size_hint_y=None, bg="#111827", border="#263244")
        insights_panel.bind(minimum_height=insights_panel.setter("height"))
        insights_panel.add_widget(section_header("UNIFIED DECISION & ENGINE SCORECARD", THEME["purple"]))
        insights_panel.add_widget(self.v8_report_insights)
        c.add_widget(insights_panel)

        self.v8_report_technical = AutoHeightLabel(min_height=dp(180),
            text="V8 technical details appear after validation.", font_size="12sp")
        technical_panel = RoundedPanel(orientation="vertical", spacing=dp(5), padding=dp(9),
                                    size_hint_y=None, bg="#111827", border="#263244")
        technical_panel.bind(minimum_height=technical_panel.setter("height"))
        technical_panel.add_widget(section_header("INDIVIDUAL ENGINE ANALYTICS & EVIDENCE", THEME["orange"]))
        technical_panel.add_widget(self.v8_report_technical)
        c.add_widget(technical_panel)

        # Each engine gets its own independently scrollable-height card and score/evidence text.
        self.v8_engine_labels = {}
        engine_titles = (
            "SIGNAL QUALITY ENGINE", "DIRECTIONAL EVIDENCE ENGINE", "TREND ENGINE",
            "MOMENTUM ENGINE", "BREAKOUT ENGINE", "CANDLE PATTERN ENGINE",
            "CANDLE BEHAVIOUR ENGINE", "MARKET STRUCTURE ENGINE", "ENTRY QUALITY ENGINE",
            "RISK ENGINE", "GUARDRAIL ENGINE", "DATA INTEGRITY ENGINE", "ML OUTCOME MODEL",
        )
        for engine_title in engine_titles:
            engine_card = RoundedPanel(orientation="vertical", spacing=dp(4), padding=dp(8),
                                       size_hint_y=None, bg="#111827", border="#263244")
            engine_card.bind(minimum_height=engine_card.setter("height"))
            engine_card.add_widget(section_header(engine_title, THEME["blue"] if "ENGINE" in engine_title else THEME["purple"]))
            engine_label = AutoHeightLabel(min_height=dp(36), text="Waiting for validated evidence.", font_size="11sp")
            self.v8_engine_labels[engine_title] = engine_label
            engine_card.add_widget(engine_label)
            c.add_widget(engine_card)
        screen.add_widget(self.scroll(c))
        return screen


    def scanner_v8_analyze(self, signal, report):
        """Build direction evidence without promoting missing/provisional data to confirmation."""
        f = report.get("technical_features", {}) or {}
        q = report.get("technical_quality", {}) or {}
        side = str((signal or {}).get("direction", f.get("direction", "LONG"))).upper()
        side = side if side in ("LONG", "SHORT") else "LONG"
        bull = bear = neutral_weight = valid_weight = 0
        bull_reasons, bear_reasons, neutral_reasons = [], [], []
        weights = {"trend_1h": 20, "trend_15m": 20, "trend_5m": 15}
        mtf_confirmed = {"bull": 0, "bear": 0, "unknown": 0, "provisional": 0}
        for key, weight in weights.items():
            value = str(f.get(key, "") or "").upper()
            provisional = ((key == "trend_15m" and bool(f.get("trend_15m_provisional"))) or
                           (key == "trend_1h" and (_num(f.get("trend_1h_bars"), 0) or 0) < 20))
            if not value or value in ("UNKNOWN", "NONE", "UNAVAILABLE"):
                mtf_confirmed["unknown"] += 1
                neutral_reasons.append(f"{key.replace('trend_', '').upper()}: unavailable")
                continue
            if provisional:
                mtf_confirmed["provisional"] += 1
                neutral_reasons.append(f"{key.replace('trend_', '').upper()}: provisional, excluded from confirmed MTF count")
                continue
            if value.startswith("BULL"):
                bull += weight; valid_weight += weight; mtf_confirmed["bull"] += 1
                bull_reasons.append(f"{key.replace('trend_', '').upper()} bullish (confirmed)")
            elif value.startswith("BEAR"):
                bear += weight; valid_weight += weight; mtf_confirmed["bear"] += 1
                bear_reasons.append(f"{key.replace('trend_', '').upper()} bearish (confirmed)")
            elif value.startswith(("NEUTRAL", "SIDEWAYS")):
                valid_weight += weight; neutral_weight += weight
                neutral_reasons.append(f"{key.replace('trend_', '').upper()} neutral / sideways")
            else:
                mtf_confirmed["unknown"] += 1
                neutral_reasons.append(f"{key.replace('trend_', '').upper()}: unrecognized state")

        # EMA structure is direction-normalized to the signal side.
        e9, e20 = _num(f.get("ema9")), _num(f.get("ema20"))
        if e9 is not None and e20 is not None:
            valid_weight += 15
            if e9 > e20:
                bull += 15; bull_reasons.append("EMA9 above EMA20")
            elif e9 < e20:
                bear += 15; bear_reasons.append("EMA9 below EMA20")
            else:
                neutral_weight += 15; neutral_reasons.append("EMA9 equals EMA20")
        else:
            neutral_reasons.append("EMA comparison unavailable")

        price, vwap = _num(f.get("price")), _num(f.get("vwap"))
        if price is not None and vwap is not None and vwap > 0:
            valid_weight += 10
            if price > vwap:
                bull += 10; bull_reasons.append("Price above VWAP")
            elif price < vwap:
                bear += 10; bear_reasons.append("Price below VWAP")
            else:
                neutral_weight += 10; neutral_reasons.append("Price at VWAP")
        else:
            neutral_reasons.append("VWAP comparison unavailable")

        macd = _num(f.get("macd_histogram"))
        if macd is not None:
            valid_weight += 10
            if macd > 0:
                bull += 10; bull_reasons.append("MACD histogram positive")
            elif macd < 0:
                bear += 10; bear_reasons.append("MACD histogram negative")
            else:
                neutral_weight += 10; neutral_reasons.append("MACD histogram neutral")
        else:
            neutral_reasons.append("MACD histogram unavailable")

        # Breakout/retest are assigned to the signal side, not always to bullish evidence.
        breakout_raw, retest_raw = f.get("breakout_confirmed"), f.get("retest_confirmed")
        for raw, label in ((breakout_raw, "Breakout"), (retest_raw, "Retest")):
            if raw is None:
                neutral_reasons.append(f"{label} status unavailable (insufficient history)")
                continue
            valid_weight += 5
            if raw is True:
                if side == "LONG":
                    bull += 5; bull_reasons.append(f"{label} confirmed for LONG")
                else:
                    bear += 5; bear_reasons.append(f"{label} confirmed for SHORT")
            else:
                neutral_weight += 5
                neutral_reasons.append(f"{label} not confirmed")

        # Missing weight is shown separately from neutral evidence; it is not bearish or mixed evidence.
        missing_weight = max(0, 100 - valid_weight)
        observed_total = bull + bear + neutral_weight
        if observed_total <= 0:
            bias, arrow, strength = "INSUFFICIENT DATA", "—", None
        else:
            if bull > bear and bull - bear >= 15:
                bias, arrow = "BULLISH", "UP"
            elif bear > bull and bear - bull >= 15:
                bias, arrow = "BEARISH", "DOWN"
            else:
                bias, arrow = "MIXED / SIDEWAYS", "NEUTRAL"
            directional_total = bull + bear
            # Do not publish a 100% directional score from a tiny evidence sample.
            strength = round(abs(bull - bear) / directional_total * 100, 1) if directional_total >= 25 else None

        mtf_bull = mtf_confirmed["bull"]
        mtf_bear = mtf_confirmed["bear"]
        mtf_neutral = mtf_confirmed["unknown"] + mtf_confirmed["provisional"] + max(0, 3-mtf_bull-mtf_bear-mtf_confirmed["unknown"]-mtf_confirmed["provisional"])
        breakout = breakout_raw is True
        retest = retest_raw is True
        pattern_confirmed = int(breakout) + int(retest)
        pattern_waiting = 2 - pattern_confirmed
        coverage = round(valid_weight)

        conflicts = []
        momentum_conflict = None
        if bias == "BULLISH" and macd is not None and macd < 0:
            momentum_conflict = "Bearish momentum conflict: bullish directional evidence but MACD histogram is negative; swing divergence is not confirmed"
        elif bias == "BEARISH" and macd is not None and macd > 0:
            momentum_conflict = "Bullish momentum conflict: bearish directional evidence but MACD histogram is positive; swing divergence is not confirmed"
        if mtf_bull and mtf_bear:
            conflicts.append("Confirmed multi-timeframe directions conflict")
        if momentum_conflict:
            conflicts.append(momentum_conflict)
        warnings = f.get("feature_warnings", []) or []
        if coverage < 90 or warnings or mtf_confirmed["provisional"] or mtf_confirmed["unknown"]:
            integrity_status = "PARTIAL DATA"
        elif conflicts:
            integrity_status = "DATA VERIFIED • ANALYTICAL CONFLICT"
        else:
            integrity_status = "DATA VERIFIED • NO CONFLICTS"
        return {
            "features": f, "quality": q, "direction": bias, "arrow": arrow,
            "bull": bull, "bear": bear, "mixed": neutral_weight, "missing": missing_weight,
            "strength": strength, "aligned": (mtf_bull if bias == "BULLISH" else mtf_bear if bias == "BEARISH" else 0),
            "mtf_bull": mtf_bull, "mtf_bear": mtf_bear, "mtf_neutral": mtf_neutral,
            "mtf_provisional": mtf_confirmed["provisional"], "mtf_unknown": mtf_confirmed["unknown"],
            "breakout": breakout, "retest": retest,
            "pattern_confirmed": pattern_confirmed, "pattern_waiting": pattern_waiting,
            "bull_reasons": bull_reasons, "bear_reasons": bear_reasons,
            "neutral_reasons": neutral_reasons, "coverage": coverage,
            "integrity_status": integrity_status, "conflicts": conflicts,
            "momentum_divergence": momentum_conflict,
        }

    def refresh_scanner_v8(self, *_):
        r = self._last_structured_report
        if not r:
            waiting = "WAITING — NO CURRENT VALIDATED REPORT"
            self.scanner_v8_title.text = "[color=#94A3B8]No current validated Signal Doctor report[/color]"
            self.scanner_v8_output.text = waiting + "\nValidate a signal first. Previous analysis is not displayed as current."
            self.scanner_v8_insights.text = "[color=#94A3B8]No current analysis available. Cached prior scores are intentionally hidden.[/color]"
            if hasattr(self, "scanner_v8_decision_label"):
                self.scanner_v8_decision_label.text = "[color=#FBBF24][b]WAITING FOR VALIDATED REPORT[/b][/color]"
            if hasattr(self, "scanner_v8_opportunity_label"):
                self.scanner_v8_opportunity_label.text = "[color=#94A3B8]Unified decision score: —/100 • no current report[/color]"
            for engine_label in getattr(self, "v8_engine_labels", {}).values():
                engine_label.text = "[color=#94A3B8]No current validated evidence.[/color]"
            for chart in (getattr(self, "scanner_v8_direction_pie", None),
                          getattr(self, "scanner_v8_mtf_pie", None),
                          getattr(self, "scanner_v8_pattern_pie", None)):
                if chart: chart.set_data([], "Waiting for report", "No current validated data")
            if hasattr(self, "v8_report_insights"):
                self.v8_report_insights.text = self.scanner_v8_insights.text
                self.v8_report_technical.text = self.scanner_v8_output.text
                if hasattr(self, "v8_report_identity"):
                    self.v8_report_identity.text = self.scanner_v8_title.text
            return
        signal = getattr(self, "_last_validated_signal", {}) or {}
        if not signal:
            # The report still carries direction and some identifiers; this fallback is display-only.
            signal = {"stock": self.info_stock.text, "direction": "LONG"}
        self.refresh_scanner_v8_from_data(signal, r)

    def refresh_scanner_v8_from_data(self, signal, report):
        try:
            d = self.scanner_v8_analyze(signal, report)
            lifecycle_verdict = str(report.get("verdict", "") or "").upper()
            entry_triggered = bool(report.get("entry_triggered"))
            t1_hit = bool(report.get("t1_hit")) or "T1 HIT" in lifecycle_verdict or "T1 CONVERTED" in str(report.get("status", "")).upper()
            t2_hit = bool(report.get("t2_hit")) or lifecycle_verdict == "T2 HIT"
            sl_hit = bool(report.get("sl_hit")) or lifecycle_verdict == "SL HIT"
            ambiguous = bool(report.get("ambiguous_sequence")) or "AMBIGUOUS" in lifecycle_verdict
            existing_trade_mode = bool(entry_triggered or t1_hit or t2_hit or sl_hit)
            self.scanner_v8_direction_pie.set_data(
                [("Bullish", d["bull"], "#22C55E"), ("Bearish", d["bear"], "#F87171"), ("Neutral", d["mixed"], "#64748B"), ("Missing", d["missing"], "#334155")],
                f"{d['direction']} {d['arrow']}", f"Direction strength {d['strength']}%")
            self.scanner_v8_mtf_pie.set_data(
                [("Bull", d["mtf_bull"], "#22C55E"), ("Bear", d["mtf_bear"], "#F87171"), ("Neutral / missing", d["mtf_neutral"], "#64748B")],
                f"Confirmed BULL {d['mtf_bull']} / BEAR {d['mtf_bear']}", "Provisional / missing excluded")
            self.scanner_v8_pattern_pie.set_data(
                [("Confirmed", d["pattern_confirmed"], "#F59E0B"), ("Waiting", d["pattern_waiting"], "#64748B")],
                f"{d['pattern_confirmed']}/2 confirmed", "Breakout & retest")
            q = d["quality"]
            components = q.get("components", {}) or {}
            component_lines = "\n".join(f"{k.replace('_',' ').title()}: {v}" for k, v in components.items()) or "Component scores unavailable"
            warnings = d["features"].get("feature_warnings", []) or []
            report_text = (
                f"SCANNER V8.4 • ADAPTIVE EVIDENCE INTEGRITY\nSTOCK: {signal.get('stock', d['features'].get('symbol', '—'))}\n\n"
                f"DIRECTION: {d['direction']} {d['arrow']}\nDIRECTIONAL EVIDENCE STRENGTH: {d['strength']}% (NOT WIN PROBABILITY)\n"
                f"ML CANDLE BEHAVIOUR: {d['features'].get('ml_behaviour', {}).get('behaviour', 'UNAVAILABLE')} | EVIDENCE SCORE: {d['features'].get('ml_behaviour', {}).get('score', '—')} | FEATURE COVERAGE: {d['features'].get('ml_behaviour', {}).get('coverage_pct', 0)}% (NOT A PREDICTION)\n"
                f"ML OUTCOME MODEL: {d['features'].get('ml_prediction', {}).get('predicted_class') or d['features'].get('ml_prediction', {}).get('reason', 'NOT AVAILABLE')} (RESEARCH ONLY)\n"
                f"SCORE MEANINGS: Trend strength / Momentum / Entry quality / Risk score are separate metrics.\nINTEGRITY: {d['integrity_status']} • COVERAGE: {d['coverage']}%\n"
                f"BULL EVIDENCE: {d['bull']}\nBEAR EVIDENCE: {d['bear']}\n"
                f"MULTI-TIMEFRAME: 1H {d['features'].get('trend_1h','—')} | 15M {d['features'].get('trend_15m','—')} | 5M {d['features'].get('trend_5m','—')}\n"
                f"BREAKOUT: {'CONFIRMED' if d['breakout'] else 'NOT CONFIRMED'} | RETEST: {'CONFIRMED' if d['retest'] else 'NOT CONFIRMED'}\n\n"
                f"SIGNAL DOCTOR TECHNICAL SCORE: {q.get('score','—')}/100 | GRADE {q.get('grade','—')} | {q.get('action','—')}\n\n"
                f"DIRECTION REASONS:\n" + "\n".join(d['bull_reasons'] + d['bear_reasons'] + d['neutral_reasons']) + "\n\n"
                f"TECHNICAL COMPONENTS:\n{component_lines}\n\n"
                f"DATA / FEATURE WARNINGS:\n" + ("\n".join(warnings) if warnings else "None") + "\n\n" + f"EVIDENCE INTEGRITY: {d['integrity_status']} | COVERAGE: {d['coverage']}% | CONFLICTS: {'; '.join(d['conflicts']) if d['conflicts'] else 'None'}" +
                "\n\nNote: V8 reads Signal Doctor Pro's latest validation data. Scores are evidence-weighted heuristics, not a win-probability forecast."
            )
            # Unified V8.3 feature adapter: derive each tile from the same normalized
            # V3.1 feature dictionary. Missing inputs are not scored as zero.
            f8 = d["features"] or {}
            def clamp100(v):
                return max(0, min(100, int(round(v))))
            def score_from_points(points, maximum, min_evidence=1):
                return clamp100(100.0 * points / maximum) if maximum and maximum >= min_evidence else None

            # Trend score V3.6: fixed 100-point scale prevents MTF-only evidence
            # from saturating the tile. Alignment is one input, not trend strength.
            trend_pts, trend_evidence = 0, 0
            trend_weights = (("trend_1h", 18), ("trend_15m", 12), ("trend_5m", 10))
            for tk, tw in trend_weights:
                tv = str(f8.get(tk, "")).upper()
                provisional = ((tk == "trend_15m" and bool(f8.get("trend_15m_provisional"))) or
                               (tk == "trend_1h" and (_num(f8.get("trend_1h_bars"), 0) or 0) < 20))
                if tv.startswith(("BULL", "BEAR")) and not provisional:
                    trend_evidence += tw
                    if tv.startswith(d["direction"][:4]): trend_pts += tw
            e9v, e20v, e50v = (_num(f8.get(k)) for k in ("ema9", "ema20", "ema50"))
            if e9v is not None and e20v is not None:
                trend_evidence += 30
                ema_aligned = ((d["direction"] == "BULLISH" and e9v > e20v) or
                               (d["direction"] == "BEARISH" and e9v < e20v))
                if ema_aligned:
                    trend_pts += 20
                    # Separation adds strength only when EMA ordering agrees with the signal side.
                    sep_pct = abs(e9v-e20v)/max(abs(e20v), 1e-9)*100
                    trend_pts += min(10, round(sep_pct/0.5*10)) if sep_pct >= 0.05 else 0
            slope8 = _num(f8.get("ema20_slope_pct", f8.get("trend_1h_slope_pct")))
            if slope8 is not None:
                trend_evidence += 10
                directional_slope = slope8 if d["direction"] == "BULLISH" else -slope8
                trend_pts += max(0, min(10, round(directional_slope/0.25*10)))
            structure8 = str(f8.get("trend_1h_structure", f8.get("market_structure", ""))).upper()
            if structure8 in ("HH/HL", "LH/LL"):
                trend_evidence += 20
                if (d["direction"] == "BULLISH" and structure8 == "HH/HL") or (d["direction"] == "BEARISH" and structure8 == "LH/LL"):
                    trend_pts += 20
            trend_tile = clamp100(trend_pts) if trend_evidence > 0 else None
            trend_maturity = clamp100(trend_evidence)  # separate evidence-maturity indicator
            v3_trend_component = _num(components.get("trend"))
            if trend_tile is None:
                score_reconciliation = "Trend score insufficient: no valid trend evidence is available."
            elif v3_trend_component is None:
                score_reconciliation = "Original V3 trend component unavailable; V8 trend score shown independently."
            elif abs(trend_tile - v3_trend_component * 5) >= 35:
                score_reconciliation = (f"Large scale difference: V8 Trend Strength {trend_tile}/100 vs V3 trend component "
                                    f"{v3_trend_component:g}/20. Not directly comparable: V3 technical contribution and V8 trend-strength models use different inputs/denominators; do not treat as a scoring contradiction.")
            else:
                score_reconciliation = (f"V8 Trend Strength {trend_tile}/100; original V3 trend component "
                                    f"{v3_trend_component:g}/20. Models use different evidence scales.")

            # Momentum: RSI zone + directional MACD evidence, normalized by available evidence.
            mom_pts, mom_max = 0, 0
            rsi8 = _num(f8.get("rsi"))
            if rsi8 is not None and 0 <= rsi8 <= 100:
                mom_max += 60
                if d["direction"] == "BULLISH":
                    mom_pts += 60 if 52 <= rsi8 <= 68 else 40 if 48 <= rsi8 < 52 or 68 < rsi8 <= 74 else 20 if 40 <= rsi8 < 48 else 0
                elif d["direction"] == "BEARISH":
                    mom_pts += 60 if 32 <= rsi8 <= 48 else 40 if 48 < rsi8 <= 52 or 26 <= rsi8 < 32 else 20 if 52 < rsi8 <= 60 else 0
            macd8 = _num(f8.get("macd_histogram"))
            if macd8 is not None:
                mom_max += 40
                if (d["direction"] == "BULLISH" and macd8 > 0) or (d["direction"] == "BEARISH" and macd8 < 0): mom_pts += 40
            momentum_tile = score_from_points(mom_pts, mom_max)


            # Entry quality: signal-price proximity, VWAP alignment, setup and R:R.
            entry_pts, entry_max = 0, 0
            px8, ent8, vw8 = _num(f8.get("price")), _num(signal.get("entry")), _num(f8.get("vwap"))
            if px8 is not None and ent8 is not None and ent8 > 0:
                entry_max += 35
                dev = abs(px8-ent8)/ent8*100
                entry_pts += 35 if dev <= .35 else 24 if dev <= .8 else 8
            if px8 is not None and vw8 is not None:
                entry_max += 25
                if (d["direction"] == "BULLISH" and px8 >= vw8) or (d["direction"] == "BEARISH" and px8 <= vw8): entry_pts += 25
            if f8.get("breakout_confirmed") is not None:
                entry_max += 20
                if f8.get("breakout_confirmed") is True: entry_pts += 20
            if f8.get("retest_confirmed") is not None:
                entry_max += 20
                if f8.get("retest_confirmed") is True: entry_pts += 20
            entry_tile = score_from_points(entry_pts, entry_max)
            if existing_trade_mode:
                entry_tile = None  # pre-entry readiness is not a post-entry management metric


            # Risk: R:R, stop distance vs ATR, and capital/quantity feasibility.
            risk_pts, risk_max = 0, 0
            rr8 = _num(f8.get("rr_t1"))
            sl8 = _num(signal.get("sl"))
            atr8 = _num(f8.get("atr_pct"))
            if rr8 is not None:
                risk_max += 50
                risk_pts += 50 if rr8 >= 2 else 35 if rr8 >= 1.5 else 20 if rr8 >= 1.2 else 0
            if px8 is not None and sl8 is not None and px8 > 0:
                risk_max += 30
                stop_pct = abs(px8-sl8)/px8*100
                risk_pts += 30 if stop_pct <= 2 else 20 if stop_pct <= 4 else 8 if stop_pct <= 6 else 0
            if atr8 is not None and px8 is not None and px8 > 0:
                risk_max += 20
                atr_pct8 = atr8
                risk_pts += 20 if atr_pct8 <= 2 else 12 if atr_pct8 <= 4 else 5 if atr_pct8 <= 6 else 0
            risk_tile = score_from_points(risk_pts, risk_max)
            score_map = {"trend": trend_tile, "momentum": momentum_tile, "entry": entry_tile, "risk": risk_tile}
            for key, val in score_map.items():
                display = "INSUFFICIENT DATA" if val is None else f"{val} / 100"
                self.scanner_v8_score_labels[key].text = f"[color=#CBD5E1][b]{display}[/b][/color]"
            overall = q.get("score", "—")
            # V8 composite is a transparent heuristic, not a win probability.
            mtf_alignment_pct = round((d["aligned"] / 3) * 100) if d["direction"] in ("BULLISH", "BEARISH") else 0
            setup_pct = round((d["pattern_confirmed"] / 2) * 100)
            v3_quality_pct = _num(overall, 0) or 0
            v8_base_opportunity = round(0.40 * (d.get("strength") or 0) + 0.30 * mtf_alignment_pct + 0.20 * setup_pct + 0.10 * v3_quality_pct)
            conflict_penalty = min(30, 15 * len(d["conflicts"]))
            v8_opportunity = max(0, v8_base_opportunity - conflict_penalty)
            # Evidence conflicts cap opportunity score; this is a heuristic ranking, not probability.
            if d["conflicts"]:
                v8_opportunity = min(v8_opportunity, 59)
            if not d["breakout"] or not d["retest"]:
                v8_opportunity = min(v8_opportunity, 69)
            freshness = d["features"].get("data_fresh")
            last_candle_diag = d["features"].get("last_candle_time") or d["features"].get("candle_time")
            data_age_diag = d["features"].get("data_age_minutes")
            # V3.8 integrity rule: boolean PASS is insufficient without visible timestamp/age.
            if not last_candle_diag or str(last_candle_diag).upper() in ("UNAVAILABLE", "UNKNOWN", "NONE") or data_age_diag is None:
                freshness = None
            freshness_note = next((w for w in (d["features"].get("feature_warnings", []) or [])
                                if "stale" in str(w).lower() or "outside current session" in str(w).lower()), None)
            if freshness is None and not freshness_note:
                freshness_note = "Freshness timestamp or data-age diagnostics unavailable"
            unified = unified_trade_decision(
                d["direction"], d["mtf_bull"], d["mtf_bear"], d["breakout"], d["retest"],
                d["conflicts"], _num(overall), entry_tile, data_fresh=freshness, freshness_note=freshness_note)
            verdict = unified["decision"]

            # Lifecycle-aware classification: once a trade has triggered, V8
            # must report the observed trade state, not issue a fresh-entry WAIT.
            # Freshness still appears separately as a monitoring/data-integrity
            # warning and never fabricates T2/SL outcomes.
            if ambiguous:
                verdict = "MANUAL REVIEW — AMBIGUOUS CANDLE SEQUENCE"
                decision_reasons = ["Candle chronology is ambiguous; no terminal outcome is asserted."]
            elif t2_hit:
                verdict = "T2 HIT — TRADE TARGET COMPLETED"
                decision_reasons = ["Target 2 is confirmed by the linked Signal Doctor lifecycle report."]
            elif sl_hit:
                verdict = "SL HIT — TRADE STOPPED"
                decision_reasons = ["Stop loss is confirmed by the linked Signal Doctor lifecycle report."]
            elif t1_hit:
                verdict = "T1 HIT — POST-T1 MANAGEMENT"
                decision_reasons = [
                    "Target 1 is confirmed by the linked Signal Doctor lifecycle report.",
                    "This is an existing trade, not a new-entry opportunity.",
                    "T2 and post-T1 stop outcome remain pending until audited candle evidence confirms them."
                ]
            elif entry_triggered:
                verdict = "ENTRY TRIGGERED — TRADE TRACKING"
                decision_reasons = [
                    "Entry is already triggered; evaluate trade management rather than new-entry eligibility.",
                    "Freshness / evidence warnings remain visible separately."
                ]
            else:
                decision_reasons = unified["reasons"]

            # V8.4: opportunity is a pre-entry metric only. Existing trades are
            # displayed in management mode; do not show a misleading 0/100 opportunity.
            if existing_trade_mode:
                v8_opportunity_display = "NOT APPLICABLE — EXISTING TRADE"
            else:
                v8_opportunity_display = f"{v8_opportunity}/100"

            # Each engine remains independently scored. The unified score is a
            # transparent weighted synthesis of available engine outputs only.
            v3 = report.get("v3_intelligence", {}) or {}
            structure_engine = v3.get("market_structure", {}) or {}
            entry_engine = v3.get("entry_quality", {}) or {}
            guardrail_engine = report.get("decision_guardrails", {}) or {}
            pattern_engine = report.get("pattern_decision_intelligence", {}) or {}
            ml_behaviour = f8.get("ml_behaviour", {}) or {}
            breakout_engine = f8.get("breakout_strength", {}) or {}
            candle_engine = f8.get("candlestick_patterns", {}) or {}
            engine_scores = [
                ("Directional evidence", d.get("strength"), 15),
                ("Signal quality", _num(q.get("score")), 20),
                ("Trend", trend_tile if trend_evidence > 0 else None, 15),
                ("Momentum", momentum_tile, 10),
                ("Breakout", _num(breakout_engine.get("score")), 10),
                ("Candle behaviour", _num(ml_behaviour.get("score")), 10),
                ("Entry quality", None if existing_trade_mode else _num(entry_engine.get("score", entry_tile)), 10),
                ("Risk", risk_tile, 10),
            ]
            available_engines = [(name, float(score), weight) for name, score, weight in engine_scores if score is not None]
            unified_weight = sum(weight for _, _, weight in available_engines)
            unified_score = (round(sum(score * weight for _, score, weight in available_engines) / unified_weight)
                             if unified_weight else None)
            unified_coverage = unified_weight
            unified_score_display = "INSUFFICIENT DATA" if unified_score is None else f"{unified_score}/100"
            if not existing_trade_mode and not ambiguous:
                if freshness is not True:
                    verdict = "WAIT — STALE / UNVERIFIED DATA"
                    decision_reasons = ["Freshness is not verified; new-entry decisions are blocked."]
                elif unified_score is None or unified_coverage < 40:
                    verdict = "WAIT — INSUFFICIENT ENGINE EVIDENCE"
                    decision_reasons = ["Too few independent engine outputs are available to form a reliable unified assessment."]
                elif unified_score < 40:
                    verdict = "REJECT — UNIFIED EVIDENCE SCORE LOW"
                    decision_reasons = [f"Unified evidence score is {unified_score}/100, below the minimum review threshold of 40."]
                elif unified_score < 60:
                    verdict = "WAIT — UNIFIED EVIDENCE NOT STRONG ENOUGH"
                    decision_reasons = [f"Unified evidence score is {unified_score}/100; at least 60 is required for a trade-eligible candidate."]
                elif d.get("direction") not in ("BULLISH", "BEARISH"):
                    verdict = "WAIT — DIRECTION UNRESOLVED"
                    decision_reasons = ["Directional engine has not established a bullish or bearish thesis."]
                elif entry_tile is None:
                    verdict = "WAIT — ENTRY EVIDENCE INSUFFICIENT"
                    decision_reasons = ["Entry-readiness engine has insufficient evidence; directional strength alone cannot authorize entry."]
                elif _num(overall) is None:
                    verdict = "WAIT — TECHNICAL QUALITY UNAVAILABLE"
                    decision_reasons = ["Signal quality engine did not return a valid score."]
                elif not d.get("breakout") or not d.get("retest"):
                    verdict = "WAIT — BREAKOUT / RETEST NOT CONFIRMED"
                    decision_reasons = ["Unified score is adequate, but breakout and retest confirmation are mandatory setup gates."]
                elif (_num(overall) is not None and _num(overall) < 50) or entry_tile < 50:
                    verdict = "REJECT — SETUP QUALITY INSUFFICIENT"
                    decision_reasons = ["Unified score cannot override weak technical quality or entry readiness."]
                else:
                    verdict = f"TRADE-ELIGIBLE CANDIDATE — {d['direction']}"
                    decision_reasons = ["Unified score threshold passed.", "Technical quality, entry readiness, breakout, retest and freshness gates passed."]
            engine_score_lines = [
                f"{name}: {'INSUFFICIENT DATA' if score is None else f'{score:.0f}/100'}"
                for name, score, _weight in engine_scores
            ]
            unified_reasons = []
            if d.get("direction") == "INSUFFICIENT DATA":
                unified_reasons.append("Directional engine lacks sufficient valid evidence")
            elif d.get("direction") == "MIXED / SIDEWAYS":
                unified_reasons.append("Directional evidence is balanced; no decisive directional edge")
            if d.get("conflicts"):
                unified_reasons.extend(d["conflicts"])
            if not existing_trade_mode:
                if not d.get("breakout"):
                    unified_reasons.append("Breakout is not confirmed")
                if not d.get("retest"):
                    unified_reasons.append("Retest is not confirmed")
            if d["features"].get("data_fresh") is not True:
                unified_reasons.append("Freshness is stale or unverified; new-entry decision is blocked")
            if q.get("reasons"):
                unified_reasons.extend(str(x) for x in q.get("reasons", [])[:4])
            unified_reasons.extend(str(x) for x in (guardrail_engine.get("warnings", []) or [])[:4])
            if existing_trade_mode:
                unified_reasons.append("Existing trade lifecycle takes priority; no new-entry recommendation is issued")
            if ambiguous:
                unified_reasons.append("Ambiguous candle sequence requires manual audit")
            unified_reasons = list(dict.fromkeys(unified_reasons))
            if not unified_reasons:
                unified_reasons = ["Available engine evidence is directionally consistent; continue lifecycle monitoring"]
            for reason in decision_reasons:
                if reason not in unified_reasons:
                    unified_reasons.append(reason)
            decision_reasons = unified_reasons

            raw_components = components
            raw_component_total = sum(_num(v, 0) or 0 for v in raw_components.values())
            f_coverage = f8
            sector_denominator = 90 + (5 if _num(f_coverage.get("market_breadth")) is not None else 0) + (5 if _num(f_coverage.get("sector_strength")) is not None else 0)
            technical_score_note = (f"Component subtotal {raw_component_total:g}/{sector_denominator}; normalized score {q.get('score','—')}/100. "
                                    "Normalization explains why component points need not add to the displayed percentage.")

            engine_analytics_lines = [
                "ENGINE-BY-ENGINE ANALYTICS (independent outputs)",
                "1) SIGNAL QUALITY ENGINE — " + (f"{q.get('score','—')}/100 | Grade {q.get('grade','—')} | {q.get('action','—')}"),
                "   Components: " + (", ".join(f"{k.replace('_',' ').title()}={v}" for k, v in components.items()) or "Unavailable"),
                "   " + technical_score_note,
                "2) DIRECTION ENGINE — " + (f"{d['direction']} | Strength {d['strength']}/100" if d.get("strength") is not None else "INSUFFICIENT DATA"),
                f"   Bull evidence={d['bull']} | Bear evidence={d['bear']} | Neutral={d['mixed']} | Missing={d['missing']} | Coverage={d['coverage']}%",
                "3) TREND ENGINE — " + (f"{trend_tile}/100 | Evidence maturity {trend_maturity}/100" if trend_evidence > 0 else "INSUFFICIENT DATA"),
                f"   Confirmed MTF: 1H={f8.get('trend_1h','—')} | 15M={f8.get('trend_15m','—')} | 5M={f8.get('trend_5m','—')} | provisional={d['mtf_provisional']} | unavailable={d['mtf_unknown']}",
                "4) MOMENTUM ENGINE — " + (f"{momentum_tile}/100" if momentum_tile is not None else "INSUFFICIENT DATA"),
                f"   RSI={f8.get('rsi','—')} | MACD histogram={f8.get('macd_histogram','—')} | MACD directional confirmation={f8.get('macd_confirmed','UNKNOWN')}",
                "5) BREAKOUT ENGINE — " + (f"{breakout_engine.get('score')}/100 | {breakout_engine.get('label','—')}" if breakout_engine.get('score') is not None else "INSUFFICIENT DATA"),
                f"   Breakout confirmed={f8.get('breakout_confirmed','UNKNOWN')} | Retest confirmed={f8.get('retest_confirmed','UNKNOWN')}",
                "6) CANDLE PATTERN ENGINE — " + (", ".join(candle_engine.get("detected", []) or []) or candle_engine.get("status", "NO PATTERN")),
                "   Candidate patterns only; completed-candle context required; pattern alone is not entry authorization.",
                "7) CANDLE BEHAVIOUR ENGINE — " + (f"{ml_behaviour.get('behaviour','UNAVAILABLE')} | Evidence {ml_behaviour.get('score','—')}/100 | Coverage {ml_behaviour.get('coverage_pct','—')}%"),
                "   Classification source: rule-based heuristic unless a trained model is explicitly identified.",
                "8) MARKET STRUCTURE ENGINE — " + f"{structure_engine.get('regime','UNKNOWN')} | {structure_engine.get('structure','UNKNOWN')} | Strength {structure_engine.get('trend_strength','UNKNOWN')}",
                "   " + ("; ".join(structure_engine.get("notes", []) or []) or "Completed-candle structure assessment"),
                "9) ENTRY QUALITY ENGINE — " + (f"{entry_engine.get('score','—')}/100 | {entry_engine.get('label','—')}" if not existing_trade_mode else "NOT APPLICABLE — EXISTING TRADE (pre-entry score not reused)"),
                "   Strengths: " + ("; ".join(entry_engine.get("strengths", []) or []) or "None recorded"),
                "   Risks: " + ("; ".join(entry_engine.get("risks", []) or []) or "None recorded"),
                "10) RISK ENGINE — " + (f"{risk_tile}/100" if risk_tile is not None else "INSUFFICIENT DATA"),
                "   R:R=" + str(f8.get("rr_t1", "—")) + " | Stop=" + str(signal.get("sl", "—")) + " | ATR=" + str(f8.get("atr_pct", "—")) + "%",
                "11) GUARDRAIL ENGINE — " + str(guardrail_engine.get("decision", "UNAVAILABLE")),
                "   " + ("; ".join(guardrail_engine.get("warnings", []) or []) or "No guardrail warnings"),
                "12) DATA INTEGRITY ENGINE — " + f"{d['integrity_status']} | Feature coverage {d['coverage']}% | Last candle {f8.get('last_candle_time','UNAVAILABLE')} | Age {f8.get('data_age_minutes','—')} min",
                "13) ML OUTCOME MODEL — " + str((f8.get("ml_prediction", {}) or {}).get("predicted_class") or (f8.get("ml_prediction", {}) or {}).get("reason", "NOT TRAINED / UNAVAILABLE")),
                "   A rule-based candle score is not a trained outcome prediction.",
            ]

            # Split the numbered engine diagnostics into separate UI cards.
            engine_title_map = {
                1: "SIGNAL QUALITY ENGINE", 2: "DIRECTIONAL EVIDENCE ENGINE",
                3: "TREND ENGINE", 4: "MOMENTUM ENGINE", 5: "BREAKOUT ENGINE",
                6: "CANDLE PATTERN ENGINE", 7: "CANDLE BEHAVIOUR ENGINE",
                8: "MARKET STRUCTURE ENGINE", 9: "ENTRY QUALITY ENGINE",
                10: "RISK ENGINE", 11: "GUARDRAIL ENGINE",
                12: "DATA INTEGRITY ENGINE", 13: "ML OUTCOME MODEL",
            }
            grouped_engine_text = {}
            active_engine = None
            for engine_line in engine_analytics_lines:
                head, sep, tail = engine_line.partition(") ")
                if sep and head.isdigit() and int(head) in engine_title_map:
                    active_engine = engine_title_map[int(head)]
                    grouped_engine_text[active_engine] = tail
                elif active_engine:
                    grouped_engine_text[active_engine] += "\n" + engine_line
            for engine_title, engine_label in getattr(self, "v8_engine_labels", {}).items():
                engine_body = grouped_engine_text.get(engine_title, "Engine evidence unavailable.")
                engine_label.text = "[color=#E2E8F0]" + escape_markup(engine_body) + "[/color]"

            def score_grade(score):
                if score is None: return "UNGRADED"
                try: score = int(score)
                except Exception: return "UNGRADED"
                return "A" if score >= 85 else "B" if score >= 70 else "C" if score >= 55 else "D" if score >= 40 else "F"
            thesis_grade = score_grade(d["strength"])
            entry_grade = score_grade(entry_tile)
            insight_lines = [
                f"DIRECTIONAL THESIS: {d['direction']} | {str(d['strength']) if d['strength'] is not None else 'INSUFFICIENT DATA'}/100 | Grade {thesis_grade} (heuristic)",
                f"ENTRY READINESS: {('INSUFFICIENT DATA' if entry_tile is None else str(entry_tile) + '/100 | Grade ' + entry_grade)}",
                f"PRE-ENTRY OPPORTUNITY: {v8_opportunity_display} (not applicable after entry; not probability)",
                f"V3.1 QUALITY SCORE: {overall}/100 • Grade {q.get('grade','—')}",
                f"V8 DIRECTION: {d['direction']} {d['arrow']} • Evidence strength {str(d['strength']) if d['strength'] is not None else 'INSUFFICIENT DATA'} (not win probability)",
                f"MTF: {d['aligned']}/3 timeframes aligned with direction",
                f"SETUP: Breakout {'✓' if d['breakout'] else '—'} | Retest {'✓' if d['retest'] else '—'}",
                f"TRADE LIFECYCLE STATE: {verdict}",
                f"V8 MODE: {'POST-ENTRY MANAGEMENT' if existing_trade_mode else 'PRE-ENTRY EVALUATION'}",
                "DECISION REASONS: " + "; ".join(decision_reasons),
                f"DATA INTEGRITY: {d['integrity_status']} • FEATURE COVERAGE: {d['coverage']}%",
                f"LINKED TRADE FLAGS: ENTRY={entry_triggered} | T1={t1_hit} | T2={t2_hit} | SL={sl_hit} | AMBIGUOUS={ambiguous}",
                "INTEGRITY EXPLANATION: Coverage measures available weighted features; PARTIAL DATA may still occur when warnings or candle/history limitations exist.",
                f"ANALYTICAL FLAGS: {'; '.join(d['conflicts'] + ([d.get('momentum_divergence')] if d.get('momentum_divergence') else [])) if (d['conflicts'] or d.get('momentum_divergence')) else 'None detected'}",
                f"FEATURE COVERAGE: Trend {('available' if trend_tile is not None else 'insufficient')} | Momentum {('available' if momentum_tile is not None else 'insufficient')} | Entry {('available' if entry_tile is not None else 'insufficient')} | Risk {('available' if risk_tile is not None else 'insufficient')}",
                f"TREND SCORE METHOD: fixed-scale evidence score (MTF 40 + EMA structure/separation 30 + slope 10 + structure 20); TREND EVIDENCE MATURITY: {trend_maturity}/100",
                "DATA QUALITY: feature coverage is separate from evidence maturity and history sufficiency; warnings can mark evidence PARTIAL despite 100% feature coverage.",
                "MOMENTUM CONFLICT: " + (d.get("momentum_divergence") or "None detected; MACD sign alone does not prove swing divergence"),
                "SCORE RECONCILIATION: " + score_reconciliation,
                "SCORE DEFINITIONS: Directional thesis=direction evidence; Trend tile=trend strength; Momentum=momentum evidence; Entry readiness=confirmation/readiness; Risk=relative risk evidence. Thesis and entry readiness are graded separately; scores are not probabilities.",
                "SCORE STATES: 0 means no positive contribution from that component; it does NOT automatically mean missing data. Missing/unavailable values are shown as INSUFFICIENT DATA.",
                "DATA FRESHNESS: " + ("PASS — timestamp and data age verified" if freshness is True else "STALE / UNVERIFIED — new entries are blocked; existing trade outcome remains governed by lifecycle evidence"),
                "LAST CANDLE: " + str(last_candle_diag or "UNAVAILABLE") +
                " | DATA AGE: " + str(data_age_diag if data_age_diag is not None else "UNAVAILABLE") + " minutes",
            ]
            insight_lines.extend([
                "",
                "UNIFIED DECISION ENGINE",
                f"UNIFIED EVIDENCE SCORE: {unified_score_display} | Engine coverage: {unified_coverage}/100 | weighted available-engine synthesis (not probability)",
                f"FINAL DECISION: {verdict}",
                "DECISION REASONS:",
                *[f"• {reason}" for reason in unified_reasons],
                "ENGINE SCORE SUMMARY:",
                *[f"• {line}" for line in engine_score_lines],
                "",
                *engine_analytics_lines,
            ])
            if hasattr(self, "scanner_v8_decision_label"):
                self.scanner_v8_decision_label.text = "[color=#FBBF24][b]" + escape_markup(str(verdict)) + "[/b][/color]"
            if hasattr(self, "scanner_v8_opportunity_label"):
                self.scanner_v8_opportunity_label.text = "[color=#CBD5E1]Unified decision score: " + str(unified_score_display) + f" • coverage {unified_coverage}/100 • heuristic, not probability[/color]"
            self.scanner_v8_insights.text = "[color=#E2E8F0]" + escape_markup("\n".join(insight_lines)) + "[/color]"
            self.scanner_v8_output.text = f"[color=#E2E8F0]{escape_markup(report_text)}[/color]"
            # Mirror live text into the dedicated V8 REPORT tab.
            self.v8_report_insights.text = self.scanner_v8_insights.text
            self.v8_report_technical.text = self.scanner_v8_output.text
            self.scanner_v8_title.text = f"[color=#E2E8F0]{escape_markup(signal.get('stock','—'))} • V8 auto-linked to current Signal Doctor report[/color]"
            if hasattr(self, "v8_report_identity"):
                self.v8_report_identity.text = self.scanner_v8_title.text
        except Exception as exc:
            write_crash_log("SCANNER V8 AUTO REPORT", exc)
            safe_error = escape_markup(str(exc) or exc.__class__.__name__)
            # Clear dependent visuals on failure: don't leave stale charts/tiles beside new errors.
            for chart_name in ("scanner_v8_direction_pie", "scanner_v8_mtf_pie", "scanner_v8_pattern_pie"):
                chart = getattr(self, chart_name, None)
                if chart is not None:
                    try:
                        chart.set_data([], "Analysis unavailable", "Refresh after correcting the render/data issue")
                    except Exception:
                        pass
            for engine_label in getattr(self, "v8_engine_labels", {}).values():
                try: engine_label.text = "[color=#F87171]Engine analysis unavailable; refresh after validation.[/color]"
                except Exception: pass
            for label in getattr(self, "scanner_v8_score_labels", {}).values():
                try:
                    label.text = "[color=#CBD5E1][b]INSUFFICIENT DATA[/b][/color]"
                except Exception:
                    pass
            if hasattr(self, "scanner_v8_decision_label"):
                self.scanner_v8_decision_label.text = "[color=#FBBF24][b]WAIT — ANALYSIS FAILED[/b][/color]"
            if hasattr(self, "scanner_v8_opportunity_label"):
                self.scanner_v8_opportunity_label.text = "[color=#94A3B8]Unified decision score unavailable[/color]"
            if hasattr(self, "scanner_v8_insights"):
                self.scanner_v8_insights.text = "[color=#F87171]Analysis failed safely. Refresh after validation; stale values cleared.[/color]"
            self.scanner_v8_output.text = f"[color=#F87171]V8 report rendering failed: {safe_error}\nPrevious analysis cleared to prevent misleading display.[/color]"
            self.v8_report_insights.text = self.scanner_v8_insights.text
            self.v8_report_technical.text = self.scanner_v8_output.text

    def scanner_v8_clear(self, *_):
        self.scanner_v8_output.text = "V8 uses Signal Doctor's latest validated report; no separate scanner input fields."
        self.v8_report_insights.text = self.scanner_v8_insights.text
        self.v8_report_technical.text = self.scanner_v8_output.text
        for chart in (self.scanner_v8_direction_pie, self.scanner_v8_mtf_pie, self.scanner_v8_pattern_pie):
            chart.set_data([], "Waiting for report", "No linked signal data")
        for engine_label in getattr(self, "v8_engine_labels", {}).values():
            engine_label.text = "[color=#94A3B8]Waiting for validated evidence.[/color]"
        for label in getattr(self, "scanner_v8_score_labels", {}).values():
            label.text = "[color=#CBD5E1][b]— / 100[/b][/color]"
        if hasattr(self, "scanner_v8_decision_label"):
            self.scanner_v8_decision_label.text = "[color=#CBD5E1][b]WAITING FOR ANALYSIS[/b][/color]"
        if hasattr(self, "scanner_v8_opportunity_label"):
            self.scanner_v8_opportunity_label.text = "[color=#94A3B8]Unified decision score: —/100 • heuristic, not probability[/color]"
        if hasattr(self, "scanner_v8_insights"):
            self.scanner_v8_insights.text = "Waiting for a validated Signal Doctor report."

    def set_output(self, text):
        self.activity_text = text
        # V3.1: always escape, so "[" / "]" in errors or reports can't break Kivy markup.
        self.output.text = f"[color=#94A3B8]{escape_markup(text)}[/color]"
        up = text.strip().upper()
        if up.startswith(("ERROR:", "VALIDATION ERROR:", "REFRESH ERROR:")) or "\nERROR —" in up:
            self.header_badge.update("ERROR", THEME["red_dark"])
        elif up.startswith(("FETCHING LIVE", "PLEASE WAIT", "PREVIOUS LIVE REQUEST")):
            self.header_badge.update("WORKING", "#B45309")
        elif up.startswith(("REQUEST COMPLETED", "LIVE REQUEST COMPLETED")):
            self.header_badge.update("DONE", THEME["blue_dark"])
        else:
            self.header_badge.update(f"{len(self.signals)} ACTIVE", THEME["blue_dark"])

    def set_network_state(self, busy):
        self.busy = busy
        for b in self.network_buttons:
            b.disabled = busy
            b.opacity = 0.55 if busy else 1.0

    def run_background(self, worker, silent=False):
        if self.busy:
            if not silent:
                self.set_output("Previous live request in progress...")
            return
        self.set_network_state(True)
        if not silent:
            self.set_output("Fetching live candles...")
        starting_text = self.activity_text

        def finish(*_):
            self.set_network_state(False)
            # Only replace the loading text if the worker did not publish a result.
            if self.activity_text == starting_text:
                self.set_output("Live request completed." if not silent else "Request completed.")

        def wrapped():
            try:
                worker()
            except Exception as exc:
                write_crash_log("BACKGROUND REQUEST", exc)
                msg = friendly_error(exc)
                Clock.schedule_once(lambda *_: self.set_output(f"Error: {msg}"), 0)
            finally:
                Clock.schedule_once(finish, 0)

        threading.Thread(target=wrapped, daemon=True).start()

    def paste_token(self):
        pasted = Clipboard.paste().strip()
        self.token_input.text = pasted
        if hasattr(self, "token_status"):
            self.token_status.text = "[color=#FBBF24]Token pasted and masked. Tap SAVE to encrypt it.[/color]"
        self.set_output("Token pasted into a masked field. Tap SAVE.")

    def save_token(self):
        token_value = self.token_input.text.strip()
        if not token_value:
            self.set_output("Paste an Upstox token before saving.")
            return
        try:
            Storage.save_token(token_value)
            self.token_input.text = ""
            if hasattr(self, "token_status"):
                self.token_status.text = "[color=#10B981]Encrypted token saved for this account. Value hidden.[/color]"
            self.set_output("Upstox token encrypted and saved. The visible field has been cleared.")
        except Exception as exc:
            self.set_output("Secure token save failed: " + friendly_error(exc))

    def load_token(self, silent=False):
        try:
            token_value = Storage.load_token()
            self.token_input.text = ""
            exists = bool(token_value)
            if hasattr(self, "token_status"):
                self.token_status.text = (
                    "[color=#10B981]Saved token available for this account. Value hidden.[/color]"
                    if exists else "[color=#94A3B8]No saved token for this account.[/color]"
                )
            if not silent:
                self.set_output("Saved token is available (hidden)." if exists else "No saved token found for this account.")
            return token_value
        except Exception as exc:
            self.token_input.text = ""
            if hasattr(self, "token_status"):
                self.token_status.text = "[color=#F87171]Token vault unavailable. Re-enter and save the token.[/color]"
            if not silent:
                self.set_output("Secure token load failed: " + friendly_error(exc))
            return ""

    def get_upstox_token(self):
        """Resolve the token for a request without rendering it in the UI."""
        if not getattr(self, "firebase", None) or not self.firebase.is_authenticated:
            raise RuntimeError("Sign in before using Upstox market data.")
        typed = self.token_input.text.strip() if hasattr(self, "token_input") else ""
        return typed or Storage.load_token()

    def set_input_mode(self, mode):
        self.input_mode = mode
        if mode == "MANUAL":
            self.import_panel.height = 0
            self.import_panel.opacity = 0
            self.import_hint.text = "[color=#64748B][size=10sp]Manual entry selected.[/size][/color]"
            self.set_output("Manual mode active.")
        elif mode == "PASTE":
            self.import_panel.height = dp(160)
            self.import_panel.opacity = 1
            self.import_hint.text = "[color=#64748B][size=10sp]Paste signal text and parse.[/size][/color]"
            self.set_output("Paste mode active.")
        else:
            self.import_panel.height = dp(160)
            self.import_panel.opacity = 1
            self.import_hint.text = "[color=#F59E0B][size=10sp]Scanner-ready hook active.[/size][/color]"
            self.set_output("Scanner mode active.")

    def set_direction(self, direction):
        self.direction_value = direction
        if hasattr(self, "long_button"):
            self.long_button.background_color = rgba("#064E3B" if direction == "LONG" else "#131823")
            self.short_button.background_color = rgba("#7F1D1D" if direction == "SHORT" else "#131823")
        if hasattr(self, "direction_hint"):
            self.direction_hint.text = f"[b][color={THEME['green'] if direction == 'LONG' else THEME['red']}]Side: {direction}[/color][/b]"

    def _raw_form(self):
        return {k: w.text.strip() for k, w in self.fields.items()} | {"direction": self.direction_value}

    def read_form(self):
        return build_signal(self._raw_form())

    def fill_form(self, s):
        self.direction_value = s.get("direction", "LONG")
        for key in ("stock", "signal_time", "entry", "sl", "t1", "t2"):
            if key in self.fields:
                value = s.get(key, "")
                self.fields[key].text = "" if value is None else (fmt(value) if key in ("entry", "sl", "t1", "t2") and value != "" else str(value))
        self.fields["signal_date"].text = s.get("signal_date", now_ist().strftime("%Y-%m-%d"))
        self.set_direction(self.direction_value)

    def load_scanner_signal(self, signal_dict):
        if not isinstance(signal_dict, dict):
            raise ValueError("Scanner signal must be a dictionary")
        signal = build_signal(signal_dict)
        self.fill_form(signal)
        self.set_input_mode("SCANNER")
        self.preview_current()
        return signal

    def paste_to_import(self):
        self.import_input.text = Clipboard.paste().strip()
        self.set_output("Clipboard pasted.")

    def preview_import(self):
        try:
            signal = parse_signal_text(self.import_input.text)
            self.fill_form(signal)
            self.pending_signal = signal
            self.preview_current()
            self.set_output("Signal parsed successfully. Confirm & Validate.")
        except Exception as exc:
            self.pending_signal = None
            self.set_output(f"Import error: {exc}")

    def preview_current(self):
        try:
            signal = self.read_form()
            self.pending_signal = signal
            rr1 = abs(signal["t1"] - signal["entry"]) / abs(signal["entry"] - signal["sl"])
            rr2 = (abs(signal["t2"] - signal["entry"]) / abs(signal["entry"] - signal["sl"])) if signal["t2"] is not None else None
            text = (f"[b]PREVIEW — {escape_markup(signal['stock'])} | {signal['direction']}[/b]\n"
                    f"Entry {signal['entry']:.2f} | SL {signal['sl']:.2f} | T1 {signal['t1']:.2f}"
                    + (f" | T2 {signal['t2']:.2f}" if signal['t2'] is not None else "")
                    + f"\nR:R T1 {rr1:.2f}:1" + (f" | T2 {rr2:.2f}:1" if rr2 is not None else ""))
            self.preview_label.text = text
            self.set_output("Preview passed local checks.")
            return signal
        except Exception as exc:
            self.pending_signal = None
            self.preview_label.text = f"[color={THEME['red']}]Error: {escape_markup(str(exc))}[/color]"
            self.set_output(f"Validation error: {exc}")
            return None

    def clear_form(self):
        self.pending_signal = None
        for key, w in self.fields.items():
            w.text = "" if key != "signal_date" else now_ist().strftime("%Y-%m-%d")
        self.set_direction("LONG")
        self.preview_label.text = "[color=#64748B]Form cleared.[/color]"
        self.set_output("Form cleared.")

    def upsert(self, signal):
        """Insert a new immutable trade, or return the existing exact trade unchanged."""
        incoming_id = str(signal.get("signal_id") or signal.get("id") or "")
        if not incoming_id:
            raise ValueError("Signal has no immutable signal_id")
        immutable_fields = ("stock", "direction", "signal_date", "signal_time",
                            "entry", "sl", "t1", "t2")
        incoming_key = tuple(str(signal.get(k, "")) for k in immutable_fields)
        with self.lock:
            for item in self.signals:
                existing_id = str(item.get("signal_id") or item.get("id") or "")
                existing_key = tuple(str(item.get(k, "")) for k in immutable_fields)
                if existing_id == incoming_id or existing_key == incoming_key:
                    return item
            self.signals.append(signal)
            Storage.save_signals(self.signals)
            return signal

    def confirm_and_validate(self):
        signal = self.preview_current()
        if signal is None:
            return
        signal = self.upsert(signal)
        self.pending_signal = signal
        try:
            token = self.get_upstox_token()
        except Exception as exc:
            self.set_output("Upstox token unavailable: " + friendly_error(exc))
            return
        self.run_background(lambda: self._validate_worker(signal, token))

    def validate_current(self):
        self.confirm_and_validate()

    def _ensure_symbols_async(self):
        if UpstoxClient._symbol_map is not None or getattr(self, "_loading_symbols", False):
            return
        self._loading_symbols = True

        def work():
            try:
                UpstoxClient()._load_map()
            except Exception as exc:
                write_crash_log("SYMBOL LOAD", exc)
            finally:
                self._loading_symbols = False

        threading.Thread(target=work, daemon=True).start()

    def update_stock_suggestions(self, widget, text):
        box = getattr(self, "stock_suggestion_box", None)
        if box is None:
            return
        box.clear_widgets()
        q = text.strip().upper()
        if len(q) < 2:
            return
        if UpstoxClient._symbol_map is None:
            self._ensure_symbols_async()
            return
        for symbol in [x for x in UpstoxClient._symbol_map if x.startswith(q)][:2]:
            box.add_widget(self.button(symbol, lambda v=symbol: self.select_stock(v),
                                       "#131823", small=True))

    def select_stock(self, symbol):
        self.fields["stock"].text = symbol
        self.stock_suggestion_box.clear_widgets()
        self.fields["entry"].focus = True

    def _validate_worker(self, signal, token):
        try:
            report = self.validate_signal(signal, token)
            Clock.schedule_once(lambda *_: self.apply_result(signal, report), 0)
            # Once a signal has been accepted and validated, keep the global tracker running.
            Clock.schedule_once(lambda *_: self.auto_start(), 0)
        except Exception as exc:
            write_crash_log("VALIDATE", exc)
            msg = friendly_error(exc)
            Clock.schedule_once(lambda *_: self.set_output(f"Error: {msg}"), 0)

    def validate_signal(self, signal, token):
        lifecycle_defaults(signal)
        if lifecycle_finalized(signal):
            raise ValueError("This signal is finalized and locked. Create a new signal with a new ID for a new trade.")
        if signal.get("session_state") == "CLOSED" or signal.get("status") == "AUDIT_PENDING":
            raise ValueError("This signal is awaiting EOD audit. Live validation is stopped after session close.")
        client = UpstoxClient(token)
        details = client.resolve_instrument_details(signal["stock"])
        instrument_key = details["instrument_key"]
        tick = safe_float(details.get("tick_size", 0), 0.0)
        # V3.1: shared signal dict is mutated only while holding the lock.
        with self.lock:
            signal["instrument_key"] = instrument_key
            signal["tick_size"] = tick
        tick_warnings = []
        if tick > 0:
            for level_name, level_key in (("Entry", "entry"), ("SL", "sl"), ("T1", "t1"), ("T2", "t2")):
                value = signal.get(level_key)
                if value is not None and not is_price_on_tick(value, tick):
                    tick_warnings.append(f"{level_name} {fmt(value)} is not aligned to instrument tick {tick:g}")
        else:
            tick_warnings.append("Instrument tick size unavailable; price-step validation skipped")
        signal_day = str(signal.get("signal_date", ""))
        if signal_day == now_ist().strftime("%Y-%m-%d"):
            candles = client.fetch_5min_candles(instrument_key)
        else:
            candles = client.fetch_historical_1min_candles(instrument_key, signal_day)
        one_minute_candles = getattr(client, "last_1m_candles", [])
        one_minute_fetch_seconds = getattr(client, "last_1m_fetch_seconds", None)
        hourly_candles, hourly_fetch_warning = None, ""
        try:
            hourly_candles = client.fetch_hourly_candles(instrument_key)
        except Exception as hourly_exc:
            hourly_fetch_warning = "Historical 1H fetch failed: " + friendly_error(hourly_exc)
            write_crash_log("HOURLY HISTORY", hourly_exc)
        try:
            ltp = client.fetch_ltp(instrument_key)
        except Exception:
            ltp = None
        policy = self.settings["post_t1_policy"]
        report = CandleValidator(policy).validate(signal, candles, ltp=ltp)
        report["validation_snapshot_state"] = canonical_validation_state(report)
        # Setup cancellation is a lifecycle/execution state, not a final outcome.
        if report["validation_snapshot_state"] == "SETUP_INVALIDATED_BEFORE_ENTRY":
            report["verdict"] = "INVALIDATED — STOP BREACHED BEFORE ENTRY"
            report["status"] = "SETUP INVALIDATED BEFORE ENTRY · EOD AUDIT PENDING"
        report["post_t1_policy"] = policy
        report["ltp_available"] = ltp is not None
        report["last_candle_time"] = candles[-1].get("timestamp", "") if candles else ""
        report["outcome_data_source"] = "COMPLETED_5M_AGGREGATED_FROM_1M"
        # Persist candle-by-candle evidence for the signal lifecycle (append/merge by candle timestamp).
        try:
            evidence_rows = build_candle_lifecycle(signal, candles)
            sid = str(signal.get("signal_id") or signal.get("id") or "")
            if sid and evidence_rows:
                with self.lock:
                    old = self.candle_evidence.get(sid, [])
                    merged = {str(x.get("timestamp")): x for x in old if x.get("timestamp")}
                    for row in evidence_rows: merged[str(row.get("timestamp"))] = row
                    self.candle_evidence[sid] = [merged[k] for k in sorted(merged)]
                    _save_candle_evidence(self.candle_evidence)
                report["candle_evidence_count"] = len(self.candle_evidence.get(sid, []))
                report["candle_evidence"] = self.candle_evidence.get(sid, [])
        except Exception as track_exc:
            write_crash_log("5M CANDLE EVIDENCE", track_exc)
            report["candle_evidence_error"] = str(track_exc)
        # Preserve authoritative 1-minute OHLCV separately for 3/5/10 sequence analysis.
        report["_chart_candles_1m"] = [dict(x) for x in one_minute_candles]
        try:
            sid_1m = str(signal.get("signal_id") or signal.get("id") or "")
            if sid_1m and one_minute_candles:
                one_map = _load_json_map(CANDLE_1M_TRACK_FILE)
                old_1m = {str(x.get("timestamp") or x.get("dt")):x for x in one_map.get(sid_1m,[]) if isinstance(x,dict)}
                for x in one_minute_candles:
                    old_1m[str(x.get("timestamp") or x.get("dt"))] = {k:(v.isoformat() if isinstance(v,datetime) else v) for k,v in x.items()}
                one_map[sid_1m] = [old_1m[k] for k in sorted(old_1m)]
                _save_json_map(CANDLE_1M_TRACK_FILE, one_map)
        except Exception as seq_store_exc:
            write_crash_log("1M SEQUENCE EVIDENCE SAVE", seq_store_exc)
        report["data_pipeline"] = {"master_interval":"1M", "master_candle_count":len(one_minute_candles),
            "derived_5m_count":len(candles), "last_1m_timestamp":one_minute_candles[-1].get("timestamp","") if one_minute_candles else "",
            "last_5m_timestamp":candles[-1].get("timestamp","") if candles else "",
            "fetch_duration_seconds":one_minute_fetch_seconds, "aggregation":"NSE-open-aligned; complete bars only"}
        if ltp is None:
            report["feed_status"] = "LTP_UNAVAILABLE"
            report["reasons"].append("Live LTP unavailable; candle-derived outcome evidence is retained, but live assessment is suspended")
            if not is_final_verdict(report.get("verdict", ""), signal.get("t2")):
                report["verdict"] = "DATA FEED DEGRADED — CANDLE SNAPSHOT ONLY"
                report["status"] = "LIVE ASSESSMENT SUSPENDED"
                report["live_score"] = report["live_t1_chance"] = None
                report["live_t2_chance"] = report["live_sl_risk"] = None
        else:
            report["feed_status"] = "LIVE"
        report["execution_warnings"] = tick_warnings
        report["instrument_tick_size_rupees"] = tick
        if tick_warnings:
            report["reasons"].extend(tick_warnings)
            # Missing/untrusted instrument metadata is NOT proof that price levels
            # are invalid. Only a positively identified off-tick level can block
            # execution; preserve the actual candle-derived outcome.
            tick_is_known = tick > 0
            hard_tick_mismatch = tick_is_known and any(("off tick" in str(w).lower()) or ("tick mismatch" in str(w).lower()) or ("not aligned" in str(w).lower()) for w in tick_warnings)
            report["execution_valid"] = not hard_tick_mismatch
            report["tick_validation"] = "MISMATCH" if hard_tick_mismatch else "UNAVAILABLE_OR_WARNING"
            if hard_tick_mismatch and not is_final_verdict(report.get("verdict",""), signal.get("t2")):
                report["verdict"] = "EXECUTION BLOCKED — TICK SIZE MISMATCH"
                report["status"] = "EXECUTION INVALID"
        else:
            report["execution_valid"] = True
            report["tick_validation"] = "PASS"

        # Technical quality + intelligence. V3.1: each layer has its own try/except so a
        # failure in one analytics engine can no longer wipe out the quality grade,
        # features and guardrails of the others.
        now_ref = now_ist()
        closed_candles = [c for c in candles if c["dt"] + timedelta(minutes=5) <= now_ref]
        quality_features = {}
        try:
            quality_features = features_from_5m_candles(signal, candles, hourly_candles)
            # Add execution-level 1M evidence using completed bars only; retain the
            # 5M-derived feature set as the main technical scoring basis.
            now_gate = now_ist()
            closed_1m = [c for c in one_minute_candles if isinstance(c.get("dt"), datetime)
                         and c["dt"] + timedelta(minutes=1) <= now_gate]
            quality_features["master_1m_count"] = len(one_minute_candles)
            quality_features["closed_1m_count"] = len(closed_1m)
            quality_features["last_1m_timestamp"] = one_minute_candles[-1].get("timestamp", "") if one_minute_candles else ""
            quality_features["candlestick_patterns_1m"] = candle_pattern_engine(closed_1m, signal.get("direction", "LONG"))
            quality_features["breakout_strength_1m"] = breakout_strength_engine(closed_1m, signal.get("direction", "LONG"))
            if hourly_fetch_warning:
                quality_features.setdefault("feature_warnings", []).append(hourly_fetch_warning)
            report["technical_quality"] = evaluate_signal(quality_features)
            report["technical_features"] = quality_features
        except Exception as quality_exc:
            write_crash_log("QUALITY ENGINE", quality_exc)
            report["technical_quality"] = {
                "score": 0, "grade": "UNGRADED", "action": "QUALITY UNAVAILABLE",
                "direction": signal.get("direction", "LONG"), "components": {},
                "reasons": ["Technical scoring error: " + str(quality_exc)],
                "gates_passed": False, "score_is_probability": False,
            }
            report["technical_features"] = quality_features
        direction = signal.get("direction", "LONG")
        try:
            report["decision_guardrails"] = decision_guardrails(quality_features, direction)
        except Exception as exc:
            write_crash_log("GUARDRAILS", exc)
            report["decision_guardrails"] = {"warnings": ["Guardrail engine error: " + str(exc)],
                                              "tags": [], "decision": "UNKNOWN"}
        try:
            report["excursion_intelligence"] = excursion_metrics(signal, report)
        except Exception as exc:
            write_crash_log("EXCURSION", exc)
            report["excursion_intelligence"] = {}
        try:
            report["pattern_decision_intelligence"] = pattern_decision_intelligence(
                quality_features, report["technical_quality"], report["decision_guardrails"], report)
            report["decision_guardrails"]["tags"] = sorted(set(
                report["decision_guardrails"].get("tags", []) +
                report["pattern_decision_intelligence"].get("cause_tags", [])))
        except Exception as exc:
            write_crash_log("PATTERN INTELLIGENCE", exc)
            report["pattern_decision_intelligence"] = {}
        try:
            report["v3_intelligence"] = v3_intelligence_engine(quality_features, signal, report, closed_candles)
        except Exception as exc:
            write_crash_log("V3 INTELLIGENCE", exc)
            report["v3_intelligence"] = {}
        try:
            report["decision_consistency"] = decision_consistency_audit(
                quality_features, report.get("technical_quality", {}),
                report.get("decision_guardrails", {}), report, signal)
        except Exception as consistency_exc:
            write_crash_log("DECISION CONSISTENCY", consistency_exc)
            report["decision_consistency"] = {"conflicts": ["Decision consistency audit unavailable: " + str(consistency_exc)]}
        report["price_reference"] = ("LIVE_LTP" if ltp is not None else "LAST_COMPLETED_CANDLE_CLOSE")
        report["live_price_available"] = ltp is not None
        if ltp is None:
            report["reasons"].append("Live price unavailable: displayed CMP is last candle close; move is price distance, not trade P/L")
        fp = journal_fingerprint(signal, report, policy)
        with self.lock:
            repeat = is_final_verdict(report["verdict"], signal["t2"]) and signal.get("journal_fp") == fp
            snapshot_state = report.get("validation_snapshot_state", canonical_validation_state(report))
            signal.update(last_cmp=report["cmp"], last_verdict=report["verdict"],
                          status=("SETUP_INVALIDATED" if snapshot_state == "SETUP_INVALIDATED_BEFORE_ENTRY" else "TRACKING"),
                          validation_state="VALIDATED",
                          tracking_state=("WAITING_ENTRY" if snapshot_state == "WAITING_FOR_ENTRY" else "TRACKING"),
                          setup_state=snapshot_state,
                          execution_state=("NOT_TRIGGERED" if not report.get("entry_triggered") else "TRIGGERED"),
                          audit_state="NOT_DUE", last_checked_at=now_text(),
                          max_price_seen=report["max_price_seen"],
                          min_price_seen=report["min_price_seen"],
                          mfe=report["mfe"], mae=report["mae"], journal_fp=fp)
            lifecycle_event(signal, "SIGNAL_VALIDATED", {"validation_snapshot": report.get("verdict", ""),
                           "validation_status": report.get("status", ""), "snapshot_state": snapshot_state,
                           "grade": report.get("technical_quality", {}).get("grade", "")})
            if snapshot_state == "SETUP_INVALIDATED_BEFORE_ENTRY":
                lifecycle_event(signal, "SETUP_INVALIDATED_BEFORE_ENTRY", {"reason": report.get("status", ""),
                               "finalized": False})
            lifecycle_event(signal, "TRACKING_SNAPSHOT", {"cmp": report.get("cmp"),
                           "entry_triggered": report.get("entry_triggered"), "t1_hit": report.get("t1_hit"),
                           "t2_hit": report.get("t2_hit"), "sl_hit": report.get("sl_hit"),
                           "ambiguous_sequence": report.get("ambiguous_sequence")})
            report["lifecycle_state"] = "TRACKING"
            report["final_outcome"] = ""
            report["is_finalized"] = False
            Storage.save_signals(self.signals)
            if not repeat:
                Storage.append_journal(signal, report)
        # UI-only chart payload: attach after journaling so raw candles are not copied into the CSV journal.
        report["_chart_candles"] = candles[:] if candles else []
        return report

    def _tile(self, group, key, value, color=None):
        try:
            self.tiles[group][key].update(value, color)
        except Exception as exc:
            write_crash_log(f"TILE {group}.{key}", exc)

    def apply_result(self, signal, r):
        self._last_structured_report = r
        self._last_validated_signal = dict(signal or {})
        try:
            evidence = r.get("candle_evidence", [])
            lines = ["CANDLES SAVED: %d | source: completed 5-minute bars" % len(evidence),
                     "BEHAVIOR GUIDE: MOM=close change vs previous bar; VOLx=current volume / prior-20-bar avg; EMA9/20=short trend; ENTRY/T1/T2/SL=level touched from signal lifecycle.",
                     "TIME | O/H/L/C | VOL | MOM | VOLx | EMA9/20 | BEHAVIOR | ENTRY | T1 | T2 | SL | AMBIG"]
            for x in evidence[-30:]:
                behavior = ("BULL candle" if x.get("candle") == "BULLISH" else "BEAR candle" if x.get("candle") == "BEARISH" else "DOJI")
                if x.get("above_ema9") and x.get("above_ema20"): behavior += "; above EMA9/20"
                elif not x.get("above_ema9") and not x.get("above_ema20"): behavior += "; below EMA9/20"
                if x.get("volume_ratio") is not None: behavior += "; volume %s" % ("high" if x.get("volume_ratio",0)>=1.5 else "low" if x.get("volume_ratio",0)<0.7 else "normal")
                if x.get("momentum") is not None: behavior += "; momentum %s" % ("positive" if x.get("momentum",0)>0 else "negative" if x.get("momentum",0)<0 else "flat")
                lines.append("%s | %.2f/%.2f/%.2f/%.2f | %.0f | %s | %s | %.2f/%.2f | %s | %s | %s | %s | %s | %s" % (
                    x.get("timestamp",""), x.get("open",0),x.get("high",0),x.get("low",0),x.get("close",0),x.get("volume",0),
                    ("%+.2f" % x.get("momentum")) if x.get("momentum") is not None else "—",
                    ("%.2fx" % x.get("volume_ratio")) if x.get("volume_ratio") is not None else "—", x.get("ema9_sma",0),x.get("ema20_sma",0), behavior,
                    "Y" if x.get("entry_triggered") else "N", "Y" if x.get("t1_hit") else "N", "Y" if x.get("t2_hit") else "N",
                    "Y" if x.get("sl_hit") else "N", "Y" if x.get("ambiguous") else "N"))
            if not evidence: lines.append("No eligible completed post-signal 5-minute candles yet.")
            self.report_candle_timeline.text = "\n".join(lines)
        except Exception as timeline_exc: write_crash_log("UNIFIED CANDLE UI", timeline_exc)
        try:
            self.refresh_scanner_v8_from_data(self._last_validated_signal, r)
        except Exception as scanner_exc:
            write_crash_log("SCANNER V8 REFRESH", scanner_exc)
        try:
            if hasattr(self, "signal_chart"):
                self.signal_chart.update_chart(r.get("_chart_candles", []), signal, r)
            if hasattr(self, "track_chart"):
                self.track_chart.update_chart(r.get("_chart_candles", []), signal, r)
        except Exception as chart_exc:
            write_crash_log("CANDLE CHART", chart_exc)
        self._last_report_signal_key = (signal.get("stock"), signal.get("signal_date"),
                                        signal.get("signal_time"), signal.get("direction"))
        # Prevents the worker completion callback from replacing the verdict badge.
        self.activity_text = "VALIDATION RESULT"
        try:
            G, R, B, O = THEME["green"], THEME["red"], THEME["blue"], THEME["orange"]
            if "OPEN" in r["market_state"]:
                self.banner.update("MARKET OPEN — LIVE REVIEW", "LIVE",
                                   "#064E3B", G, THEME["green_dark"])
            else:
                self.banner.update("MARKET CLOSED — REVIEW", "CLOSED",
                                   "#7F1D1D", R, THEME["red_dark"])

            dcol = G if signal["direction"] == "LONG" else R
            self.info_stock.text = (f"[color=#94A3B8]Stock: [/color][b]{escape_markup(signal['stock'])}[/b] "
                                    f"[color=#94A3B8]|[/color] [b][color={dcol}]{signal['direction']}[/color][/b]")
            self.info_time.text = f"[color=#94A3B8]Signal Time: {signal['signal_date']} {signal['signal_time']}[/color]"
            self.info_checked.text = f"[color=#94A3B8]Checked At: {now_text()}[/color]"

            entry, cmp_v = signal["entry"], r["cmp"]
            fill = r["fill_price"] or entry
            move = (cmp_v - fill) if signal["direction"] == "LONG" else (fill - cmp_v)
            self._tile("levels", "entry", fmt(entry), G)
            self._tile("levels", "fill", fmt(fill) if r["entry_triggered"] else "—", G)
            self._tile("levels", "cmp", fmt(cmp_v), B)
            self._tile("levels", "sl", fmt(signal["sl"]), R)
            self._tile("levels", "t1", fmt(signal["t1"]), G)
            self._tile("levels", "t2", "—" if signal["t2"] is None else fmt(signal["t2"]), G)
            move_pct = (move / entry * 100.0) if entry else 0.0
            move_label = f"{move:+.2f} ({move_pct:+.2f}%) · NOT P/L"
            self._tile("levels", "move", move_label, G if move >= 0 else R)
            risk = (fill - signal["sl"] if signal["direction"] == "LONG"
                    else signal["sl"] - fill)
            reward1 = (signal["t1"] - fill if signal["direction"] == "LONG"
                       else fill - signal["t1"])
            reward2 = (None if signal["t2"] is None else
                       (signal["t2"] - fill if signal["direction"] == "LONG"
                        else fill - signal["t2"]))
            if risk > 0 and reward1 > 0 and (reward2 is None or reward2 > 0):
                rr1 = reward1 / risk
                rr2 = None if reward2 is None else reward2 / risk
                self._tile("levels", "rr", f"{rr1:.2f} / " + ("—" if rr2 is None else f"{rr2:.2f}"), B)
                self._tile("levels", "risk", fmt(risk), R)
                amt = self.settings.get("risk_per_trade", 0.0)
                qty_text = (str(int(amt // risk)) if amt >= risk else
                            "RISK TOO SMALL" if amt > 0 else "—")
                self._tile("levels", "qty", qty_text, O)
            else:
                self._tile("levels", "rr", "INVALID", R)
                self._tile("levels", "risk", fmt(abs(fill - signal["sl"])), R)
                self._tile("levels", "qty", "—", O)

            for key, rk in (("entry", "entry_triggered"), ("t1", "t1_hit"),
                            ("t2", "t2_hit"), ("sl", "sl_hit")):
                self._tile("seq", key, bool(r[rk]))
            if signal["t2"] is None:
                self.tiles["seq"]["t2"].value.text = "[color=#94A3B8]N/A[/color]"
            amb = r["ambiguous_sequence"]
            self.amb_label.text = (
                "[color=#94A3B8][size=10sp]Ambiguous Sequence: [/size][/color]"
                f"[b][color={O if amb else G}]{'YES' if amb else 'NO'}[/color][/b]")

            base = fill if fill else entry
            mfe_p = r["mfe"] / base * 100 if base else 0.0
            mae_p = r["mae"] / base * 100 if base else 0.0
            self._tile("exc", "mfe", f"+{fmt(r['mfe'])} ({mfe_p:.2f}%)", G)
            self._tile("exc", "mae", f"-{fmt(r['mae'])} ({mae_p:.2f}%)", R)
            self._tile("exc", "max", fmt(r["max_price_seen"]), G)
            self._tile("exc", "min", fmt(r["min_price_seen"]), R)

            # Separate observed lifecycle events from forward-looking estimates.
            # A confirmed T1 hit must not be rendered as a 0% model estimate.
            if r.get("t1_hit") and not r.get("ambiguous_sequence"):
                outcome_score = 100.0 if r.get("t2_hit") else 95.0
                self._tile("model", "score", f"{outcome_score:.1f}/100", B)
                self._tile("model", "t1", "HIT ✓", G)
                self._tile("model", "t2",
                           "N/A" if signal["t2"] is None else
                           ("HIT ✓" if r.get("t2_hit") else "PENDING"), O)
                self._tile("model", "sl",
                           "HIT" if r.get("sl_hit") else "NOT HIT", R)
            elif r.get("ambiguous_sequence"):
                self._tile("model", "score", "REVIEW", O)
                self._tile("model", "t1", "AMBIGUOUS", O)
                self._tile("model", "t2", "AMBIGUOUS" if signal["t2"] is not None else "N/A", O)
                self._tile("model", "sl", "AMBIGUOUS", O)
            else:
                live_score = safe_float(r.get("live_score"), -1.0)
                t1_est = safe_float(r.get("live_t1_chance"), -1.0)
                t2_est = safe_float(r.get("live_t2_chance"), -1.0)
                sl_est = safe_float(r.get("live_sl_risk"), -1.0)
                self._tile("model", "score",
                           f"{live_score:.1f}/100" if live_score >= 0 else "N/A", B)
                self._tile("model", "t1",
                           f"{t1_est:.1f}%" if t1_est >= 0 else "N/A", G)
                self._tile("model", "t2",
                           "N/A" if signal["t2"] is None else
                           (f"{t2_est:.1f}%" if t2_est >= 0 else "N/A"), O)
                self._tile("model", "sl",
                           f"{sl_est:.1f}%" if sl_est >= 0 else "N/A", R)

            v = r["verdict"].upper()
            if "SL HIT" in v or "FAILED" in v or v.startswith("EXIT"):
                vc, bg = R, THEME["red_dark"]
            elif "AMBIGUOUS" in v or "CAUTION" in v or "WARNING" in v or "WAIT" in v or "STOPPED" in v:
                vc, bg = O, "#92400E"
            else:
                vc, bg = G, THEME["green_dark"]
            self.verdict_label.text = f"[b][color={vc}][size=16sp]{escape_markup(r['verdict'])}[/size][/color][/b]"
            self.verdict_status.text = f"[color=#94A3B8][size=10sp]{escape_markup(r['status'])}[/size][/color]"
            snapshot_state = r.get("validation_snapshot_state", canonical_validation_state(r))
            badge_text = ("INVALIDATED" if snapshot_state == "SETUP_INVALIDATED_BEFORE_ENTRY"
                         else "ENTRY" if r.get("entry_triggered") else "WAITING")
            badge_bg = (THEME["red_dark"] if badge_text == "INVALIDATED"
                       else THEME["green_dark"] if badge_text == "ENTRY" else O)
            self.header_badge.update(badge_text, badge_bg)

            self.latest_report_text = self.plain_report(signal, r)
            quality = r.get("technical_quality", {})
            qline = (f"TECH QUALITY: {quality.get('score', '—')}/100 | {quality.get('grade', '—')} | "
                     f"{quality.get('action', 'NOT SCORED')} | DATA {quality.get('data_quality', '—')}%") if quality else ""
            lines = [qline] if qline else []
            lines += ["- " + x for x in r["reasons"][-5:]]
            self.output.text = "\n".join(f"[color=#94A3B8]{escape_markup(x)}[/color]" for x in lines) \
                or "[color=#94A3B8]- Complete.[/color]"
        except Exception as exc:
            write_crash_log("APPLY RESULT", exc)
            self.set_output(f"Render error: {exc}")

    @staticmethod
    def plain_report(s, r):
        tq = r.get("technical_quality", {})
        tf = r.get("technical_features", {})
        bp = tf.get("breakout_strength", {}) or {}
        cp = tf.get("candlestick_patterns", {}) or {}
        return "\n".join([
            f"{r['market_state']}",
            f"{s['stock']} {s['direction']} | {s['signal_date']} {s['signal_time']}",
            f"Entry {fmt(s['entry'])} | CMP {fmt(r['cmp'])} | SL {fmt(s['sl'])} | T1 {fmt(s['t1'])}",
            f"VERDICT: {r['verdict']} ({r['status']})",
            ("DECISION CONSISTENCY: " + str(r.get("decision_consistency", {}))),
            ("DATA PIPELINE: " + str(r.get("data_pipeline", {}))),
            (f"TECHNICAL QUALITY: {tq.get('score', '—')}/100 | Grade {tq.get('grade', '—')} | {tq.get('action', 'NOT SCORED')} | Core data completeness {tq.get('data_quality', '—')}%"),
            ("Technical factors: " + "; ".join(f"{k}={v}" for k, v in tq.get("components", {}).items())),
            "Model percentages are heuristic score-derived estimates, not calibrated win probabilities.",
            ("PRICE ACTION / CANDLE REVIEW (5M): " + (", ".join(cp.get("detected", [])) or "No heuristic pattern detected")),
            ("1M MICRO-PATTERNS: " + (", ".join((tf.get("candlestick_patterns_1m", {}) or {}).get("detected", [])) or "No heuristic pattern detected")),
            ("1M BREAKOUT: " + str((tf.get("breakout_strength_1m", {}) or {}).get("score", "—")) + "/100 | " + str((tf.get("breakout_strength_1m", {}) or {}).get("label", "UNAVAILABLE"))),
            ("CANDLE STATUS: " + str(cp.get("status", "UNAVAILABLE"))),
            ("CANDLE METRICS: " + str(cp.get("metrics", {}))),
            ("BREAKOUT STRENGTH: " + (str(bp.get("score")) + "/100 | " + str(bp.get("label"))) if bp.get("score") is not None else "BREAKOUT STRENGTH: " + str(bp.get("label", "UNAVAILABLE"))),
            ("BREAKOUT LEVEL: " + str(bp.get("level", "—")) + " | CLOSE BEYOND: " + str(bp.get("close_beyond_pct", "—")) + "% | RVOL: " + str(bp.get("rvol", "—"))),
            ("BREAKOUT SCORE PARTS: " + str(bp.get("components", {}))),
            "Price-action labels are heuristic evidence, not probabilities or trade instructions.",
            ("Execution notes: " + "; ".join(r.get("execution_warnings", []))),
            ("Why: " + "; ".join(r["reasons"])),
            ("Quality notes: " + "; ".join(tq.get("reasons", []))),
            ("Data notes: " + "; ".join(tf.get("feature_warnings", []))),
            ("1H CONTEXT: " + str(tf.get("trend_1h", "UNKNOWN")) + " | " + str(tf.get("trend_1h_strength", "UNKNOWN")) + " | " + str(tf.get("trend_1h_alignment", "UNKNOWN")) + " | STRUCTURE " + str(tf.get("trend_1h_structure", "UNKNOWN"))),
            ("DECISION GUARDRAILS: " + "; ".join(r.get("decision_guardrails", {}).get("warnings", []))),
            ("CAUSE TAGS: " + ", ".join(r.get("decision_guardrails", {}).get("tags", []))),
            ("EXCURSION: " + str(r.get("excursion_intelligence", {}))),
        ])

    @staticmethod
    def _finished(s):
        lifecycle_defaults(s)
        return lifecycle_finalized(s)

    def refresh_all(self, silent=False):
        try:
            token = self.get_upstox_token()
        except Exception as exc:
            if not silent:
                self.set_output("Upstox token unavailable: " + friendly_error(exc))
            return
        today = now_ist().strftime("%Y-%m-%d")
        newly_pending, pending = [], []
        with self.lock:
            for signal in self.signals:
                lifecycle_defaults(signal)
                if signal.get("signal_date") != today and not self._finished(signal):
                    if signal.get("audit_state") != "AUDIT_PENDING":
                        signal["session_state"] = "CLOSED"
                        signal["tracking_state"] = "STOPPED_SESSION_END"
                        signal["audit_state"] = "AUDIT_PENDING"
                        signal["status"] = "AUDIT_PENDING"
                        signal["audit_pending_at"] = now_text()
                        lifecycle_event(signal, "SESSION_CLOSED", {"reason": "intraday session ended"})
                        lifecycle_event(signal, "EOD_AUDIT_PENDING", {"reason": "await candle-based outcome verification"})
                        newly_pending.append(signal)
                    pending.append(signal)
            if newly_pending:
                Storage.save_signals(self.signals)
            todo = [s for s in self.signals
                    if s.get("signal_date") == today
                    and s.get("session_state") != "CLOSED"
                    and not self._finished(s)]
        if not todo and not pending:
            if not silent:
                self.set_output("No active signals for today.")
            return
        self.run_background(lambda: self._refresh_worker(token, silent, todo, pending), silent=silent)

    def _audit_one(self, signal, token):
        """Audit one prior-day signal (background thread). Network runs outside the lock;
        the live signal is mutated only under the lock, from an audited copy."""
        import copy as _copy
        sid = str(signal.get("signal_id") or signal.get("id") or "")
        name = f"{signal.get('stock', '?')} {signal.get('signal_date', '')}"
        with self.lock:
            if signal.get("is_finalized"):
                return f"{name}: audit already finalized"
            stored_rows = list(self.candle_evidence.get(sid, []))
            policy = self.settings["post_t1_policy"]
            can_refetch = bool(token) and (_time.time() - safe_float(signal.get("audit_last_refetch"), 0.0) > 1800)
            trial = _copy.deepcopy(signal)
        attempt = {"n": 0}

        def fetch(sig):
            attempt["n"] += 1
            client = UpstoxClient(token)
            key = sig.get("instrument_key") or client.resolve_instrument_details(sig["stock"])["instrument_key"]
            bars_5m = client.fetch_historical_1min_candles(key, sig["signal_date"])
            try:
                bars_1m = getattr(client,"last_1m_candles",[]) or []
                if bars_1m:
                    one_map=_load_json_map(CANDLE_1M_TRACK_FILE)
                    old={str(x.get("timestamp") or x.get("dt")):x for x in one_map.get(sid,[]) if isinstance(x,dict)}
                    for x in bars_1m:
                        old[str(x.get("timestamp") or x.get("dt"))]={k:(v.isoformat() if isinstance(v,datetime) else v) for k,v in x.items()}
                    one_map[sid]=[old[k] for k in sorted(old)]
                    _save_json_map(CANDLE_1M_TRACK_FILE,one_map)
            except Exception as save_exc:
                write_crash_log("AUDIT 1M EVIDENCE SAVE",save_exc)
            return bars_5m

        result = run_signal_audit(trial, stored_rows, policy, fetch if can_refetch else None)
        with self.lock:
            if attempt["n"]:
                signal["audit_last_refetch"] = _time.time()
            new_rows = result.get("new_rows")
            if new_rows:
                merged = {str(x.get("timestamp")): x for x in self.candle_evidence.get(sid, []) if x.get("timestamp")}
                for row in new_rows:
                    merged[str(row.get("timestamp"))] = row
                self.candle_evidence[sid] = [merged[k] for k in sorted(merged)]
                _save_candle_evidence(self.candle_evidence)
            if result.get("ok") and not result.get("already_finalized"):
                signal.update(trial)
                report_row = dict(result["report"])
                report_row["market_state"] = "MARKET CLOSED — AUDIT FINALIZED"
                report_row["status"] = report_row.get("audit_status", "FINALIZED")
                # Use the application's existing policy-aware realised-R calculation;
                # unresolved session-end positions correctly retain None.
                report_row["realized_r"] = realized_r_for(signal, report_row, policy)
                Storage.save_signals(self.signals)
                Storage.append_journal(signal, report_row)
                # ML learns only after the immutable EOD audit has produced a decisive
                # executed-trade outcome. Incomplete/no-entry/ambiguous cases are excluded.
                try:
                    ml_sync = ml_upsert_audited_signal(
                        ML_DATASET_FILE, signal,
                        self.candle_evidence.get(sid, []),
                        report_row)
                    if ml_sync.get("eligible"):
                        ml_result = ml_train_dataset(ML_DATASET_FILE)
                        if ml_result.get("trained"):
                            ml_note = ("ML MODEL UPDATED; test balanced accuracy=" +
                                       str(ml_result.get("test_balanced_accuracy")))
                        else:
                            ml_note = "ML DATA SAVED; model not promoted: " + str(ml_result.get("reason", "safe training gate"))
                    else:
                        ml_note = "ML sample skipped: " + str(ml_sync.get("reason", "not eligible"))
                except Exception as ml_exc:
                    write_crash_log("AUTO ML LEARNING", ml_exc)
                    ml_note = "ML update deferred safely: " + friendly_error(ml_exc)
                try:
                    one_map=_load_json_map(CANDLE_1M_TRACK_FILE)
                    one_rows=one_map.get(sid,[])
                    seq_sync=sequence_upsert_audited_signal(SEQUENCE_DATASET_FILE,signal,one_rows,report_row)
                    seq_label=_sequence_outcome_label(report_row)
                    if seq_label:
                        backend_upsert_audited_outcome(str(signal.get("signal_id") or signal.get("id") or ""),seq_label,
                            report_row.get("realized_r",report_row.get("realised_r")),report_row)
                    if seq_sync.get("eligible"):
                        seq_train=train_hybrid_sequence_models(SEQUENCE_DATASET_FILE)
                        seq_note=(" | SEQUENCE HYBRID ML TRAINED: "+str(seq_train.get("balanced_accuracy"))) if seq_train.get("trained") else (" | SEQUENCE DATA SAVED; model gate: "+str(seq_train.get("reason")))
                    else: seq_note=" | SEQUENCE SAMPLE SKIPPED: "+str(seq_sync.get("reason"))
                except Exception as seq_exc:
                    write_crash_log("SEQUENCE ML AUDIT",seq_exc); seq_note=" | SEQUENCE ML deferred: "+friendly_error(seq_exc)
                return f"{name}: AUDIT FINALIZED — {report_row.get('verdict', '')} ({result.get('source')}) | {ml_note}{seq_note}"
            reason = str(result.get("reason", "Audit evidence incomplete"))
            if not signal.get("audit_pending_journaled"):
                pending_row = {
                    "market_state": "MARKET CLOSED — SESSION EXPIRY",
                    "cmp": signal.get("last_cmp", 0), "ltp_available": False,
                    "last_candle_time": "", "entry_triggered": False,
                    "entry_trigger_time": "", "t1_hit": False, "t1_hit_time": "",
                    "t2_hit": False, "t2_hit_time": "", "sl_hit": False,
                    "sl_hit_time": "", "ambiguous_sequence": False, "mfe": signal.get("mfe", 0),
                    "mae": signal.get("mae", 0), "max_price_seen": signal.get("max_price_seen", 0),
                    "min_price_seen": signal.get("min_price_seen", 0),
                    "verdict": "EOD AUDIT PENDING — SESSION CLOSED", "status": "AUDIT_PENDING",
                    "live_score": 0, "live_t1_chance": 0, "live_t2_chance": 0, "live_sl_risk": 0,
                    "reasons": ["Intraday tracking stopped; " + reason[:200]],
                    "post_t1_policy": policy,
                }
                signal["audit_pending_journaled"] = True
                Storage.save_signals(self.signals)
                Storage.append_journal(signal, pending_row)
            return f"{name}: AUDIT PENDING — {reason[:140]}"

    def _refresh_worker(self, token, silent, todo, pending=None):
        lines = []
        refreshed = []
        for s in (pending or []):
            try:
                lines.append(self._audit_one(s, token))
            except Exception as exc:
                write_crash_log(f"AUDIT {s.get('stock', '?')}", exc)
                lines.append(f"{s.get('stock', '?')}: AUDIT ERROR — {friendly_error(exc)}")
        for s in todo:
            try:
                r = self.validate_signal(s, token)
                refreshed.append((s, r))
                lines.append(f"{s['stock']} {s['direction']}: {r['verdict']} | CMP {fmt(r['cmp'])}")
            except Exception as exc:
                write_crash_log(f"REFRESH {s.get('stock', '?')}", exc)
                lines.append(f"{s.get('stock', '?')}: ERROR — {friendly_error(exc)}")
        text = "REFRESH ALL — " + now_text() + "\n" + "\n".join(lines)

        def show(*_):
            self.latest_summary_text = text
            viewed_key = self._last_report_signal_key
            if viewed_key:
                for refreshed_signal, refreshed_report in refreshed:
                    key = (refreshed_signal.get("stock"), refreshed_signal.get("signal_date"),
                           refreshed_signal.get("signal_time"), refreshed_signal.get("direction"))
                    if key == viewed_key:
                        self.apply_result(refreshed_signal, refreshed_report)
                        break
            self.set_output(text)
        Clock.schedule_once(show, 0)

    def view_signals(self):
        if not self.signals:
            self.set_output("No active signals.")
            return
        rows = [f"{i}. {s['stock']} {s['direction']} | {s.get('status', 'PENDING')} | "
                f"Validation: {s.get('last_verdict', 'NOT VALIDATED')} | Audit: {s.get('audit_state', 'NOT DUE')}"
                for i, s in enumerate(self.signals, 1)]
        self.set_output("ACTIVE SIGNALS\n" + "\n".join(rows))
        self.show("main")

    def auto_start(self):
        if self.auto_event:
            self.set_output("Auto refresh already running.")
            return
        self.auto_event = Clock.schedule_interval(
            lambda *_: (self.refresh_all(silent=True)
                        if in_refresh_window()
                        and self.auto_pause_date != now_ist().strftime("%Y-%m-%d") else None),
            AUTO_REFRESH_SECONDS)
        self.set_output("Auto refresh started (5m interval, trading days only; keep the app in the foreground).")
        self.header_badge.update("AUTO ON", THEME["green_dark"])

    def auto_stop(self):
        if self.auto_event:
            self.auto_event.cancel()
            self.auto_event = None
        self.set_output("Auto refresh stopped.")

    def export_journal(self):
        if not JOURNAL_FILE.exists():
            self.set_output("No journal yet.")
            return
        name = f"signal_doctor_journal_{now_ist().strftime('%Y%m%d_%H%M')}.csv"
        try:
            where = export_file(name, JOURNAL_FILE.read_bytes())
            self.set_output(f"Journal exported:\n{where}")
        except Exception as exc:
            self.set_output(f"Export error: {exc}")

    def copy_journal(self):
        if not JOURNAL_FILE.exists():
            self.set_output("No journal yet.")
            return
        rows = JOURNAL_FILE.read_text(encoding="utf-8").splitlines()
        Clipboard.copy("\n".join(rows[-300:]))
        self.set_output("Journal copied to clipboard.")

    def copy_report(self):
        text = (self.latest_report_text or "").replace("[b]", "").replace("[/b]", "")
        if not text:
            self.set_output("No report to copy.")
            return
        Clipboard.copy(text)
        self.set_output("Report copied.")

    def copy_summary(self):
        if not self.latest_summary_text:
            self.set_output("No summary.")
            return
        Clipboard.copy(self.latest_summary_text.replace("[b]", "").replace("[/b]", ""))
        self.set_output("Summary copied.")

    def show_intelligence(self):
        report = self._last_structured_report
        if not report:
            self.set_output("Validate a signal first to view its 1H context and decision guardrails.")
            return
        f = report.get("technical_features", {}) or {}
        g = report.get("decision_guardrails", {}) or {}
        q = report.get("technical_quality", {}) or {}
        pdi = report.get("pattern_decision_intelligence", {}) or {}
        v3 = report.get("v3_intelligence", {}) or {}
        ms = v3.get("market_structure", {}) or {}
        eq = v3.get("entry_quality", {}) or {}
        fi = v3.get("failure_intelligence", {}) or {}
        pipeline = report.get("data_pipeline", {}) or {}
        lines = [
            "SIGNAL DOCTOR PRO V3.9 — UNIFIED DECISION / UI STABILITY / DATA INTEGRITY",
            "DATA PIPELINE: MASTER 1M | 1M CANDLES: " + str(pipeline.get("master_candle_count", "UNAVAILABLE")) +
            " | DERIVED 5M: " + str(pipeline.get("derived_5m_count", "UNAVAILABLE")),
            "FETCH DURATION: " + str(pipeline.get("fetch_duration_seconds", "UNAVAILABLE")) + "s | LAST 1M: " + str(pipeline.get("last_1m_timestamp", "UNAVAILABLE")),
            f"1H TREND: {f.get('trend_1h', 'UNKNOWN')} | STRENGTH: {f.get('trend_1h_strength', 'UNKNOWN')}",
            f"ALIGNMENT: {f.get('trend_1h_alignment', 'UNKNOWN')} | STRUCTURE: {f.get('trend_1h_structure', 'UNKNOWN')}",
            f"1H EMA20: {f.get('trend_1h_ema20', '—')} | EMA50: {f.get('trend_1h_ema50', '—')} | SLOPE: {f.get('trend_1h_slope_pct', '—')}%",
            f"1H RSI(14): {f.get('trend_1h_rsi14', '—')} | BARS: {f.get('trend_1h_bars', 0)} | SOURCE: {f.get('trend_1h_source', 'UNKNOWN')}",
            f"15M TREND: {f.get('trend_15m') or 'UNAVAILABLE'}" + (" (provisional)" if f.get("trend_15m_provisional") else ""),
            "",
            "DECISION: " + str(g.get("decision", "UNKNOWN")),
        ]
        lines.extend("- " + x for x in g.get("warnings", []))
        lines.append("CAUSE TAGS: " + (", ".join(g.get("tags", [])) or "None"))
        lines.append("QUALITY: " + str(q.get("score", "—")) + "/100 | GRADE: " + str(q.get("grade", "—")) +
                     " | DATA COMPLETENESS: " + str(q.get("data_quality", "—")) + "%")
        lines.append("COMPONENTS: " + (", ".join(f"{k}={v}" for k, v in q.get("components", {}).items()) or "Unavailable"))
        lines.append("QUALITY REASONS: " + ("; ".join(q.get("reasons", [])) or "None"))
        lines.append("")
        lines.append("PATTERN DETECTED: " + (", ".join(pdi.get("patterns", [])) or "No confirmed pattern labels"))
        bp = pdi.get("breakout_strength", {}) or {}; cp = pdi.get("candlestick_patterns", {}) or {}; cm = cp.get("metrics", {}) or {}
        lines += ["", "PRICE ACTION / CANDLE REVIEW", "CANDLE PATTERNS: " + (", ".join(cp.get("detected", [])) or "No heuristic pattern detected"),
                  "PATTERN STATUS: " + str(cp.get("status", "UNAVAILABLE")), "LATEST PATTERN BAR: " + str(cp.get("latest_time", "—"))]
        if cm: lines.append("CANDLE METRICS: body=" + str(cm.get("body_pct", "—")) + "% | upper wick=" + str(cm.get("upper_wick_pct", "—")) + "% | lower wick=" + str(cm.get("lower_wick_pct", "—")) + "% | close location=" + str(cm.get("close_location_pct", "—")) + "%")
        cp1 = f.get("candlestick_patterns_1m", {}) or {}; bp1 = f.get("breakout_strength_1m", {}) or {}
        lines.append("1M MICRO-PATTERNS: " + (", ".join(cp1.get("detected", [])) or "No heuristic pattern detected") + " | STATUS: " + str(cp1.get("status", "UNAVAILABLE")))
        lines.append("1M BREAKOUT STRENGTH: " + (str(bp1.get("score")) + "/100 — " + str(bp1.get("label")) if bp1.get("score") is not None else str(bp1.get("label", "UNAVAILABLE"))))
        lines.append("1M CLOSED CANDLES: " + str(f.get("closed_1m_count", "UNAVAILABLE")) + " | 1M MASTER CANDLES: " + str(f.get("master_1m_count", "UNAVAILABLE")))
        lines += ["BREAKOUT STRENGTH: " + (str(bp.get("score")) + "/100 — " + str(bp.get("label")) if bp.get("score") is not None else str(bp.get("label", "UNAVAILABLE"))),
                  "LEVEL: " + str(bp.get("level", "—")) + " | CLOSE BEYOND: " + str(bp.get("close_beyond_pct", "—")) + "% | RVOL: " + str(bp.get("rvol", "—")) + "x",
                  "BREAKOUT COMPONENTS: " + (", ".join(f"{k}={v}" for k,v in bp.get("components", {}).items()) or "Unavailable"),
                  "BREAKOUT NOTES: " + ("; ".join(bp.get("notes", [])) or "No notes"),
                  "PRICE ACTION DISCLAIMER: Pattern/breakout labels are heuristics, not probabilities or instructions."]
        lines.append("SETUP STRENGTHS:")
        lines.extend("+ " + x for x in pdi.get("strengths", []) or ["No strong contributor confirmed"])
        lines.append("SETUP WEAKNESSES / CONFLICTS:")
        lines.extend("- " + x for x in pdi.get("weaknesses", []) or ["No major weakness detected from available features"])
        lines.append("OUTCOME CONTRIBUTION NOTES:")
        lines.extend("- " + x for x in pdi.get("outcome_notes", []) or ["No outcome notes"])
        lines.append("INTELLIGENCE TAGS: " + (", ".join(pdi.get("cause_tags", [])) or "None"))
        lines.append("EVIDENCE COVERAGE: " + str(pdi.get("evidence_coverage_pct", "—")) + "%")
        lines.append("EVIDENCE AVAILABLE: " + (", ".join(pdi.get("evidence_available", [])) or "None"))
        lines.append("EVIDENCE MISSING: " + (", ".join(pdi.get("evidence_unavailable", [])) or "None"))
        lines.append("BREAKOUT LEVEL: " + str(pdi.get("breakout_level", "—")) + " | RETEST LEVEL: " + str(pdi.get("retest_level", "—")))
        lines.append("WEAKNESS STATUS: " + str(pdi.get("weakness_status", "UNKNOWN")))
        lines.append("DISCLAIMER: " + pdi.get("disclaimer", "Heuristic contributor labels; not causal proof."))
        lines += [
            "",
            "V3 INTELLIGENCE ENGINES",
            f"MARKET REGIME: {ms.get('regime', 'UNKNOWN')} | TREND: {ms.get('trend_strength', 'UNKNOWN')} | STRUCTURE: {ms.get('structure', 'UNKNOWN')}",
            f"STRUCTURE RANGE: {ms.get('range_low', '—')}–{ms.get('range_high', '—')} | BREAKOUT: {ms.get('breakout', '—')} | ALIGNMENT: {ms.get('directional_alignment', '—')}",
            "STRUCTURE NOTES: " + "; ".join(ms.get("notes", [])),
            f"ENTRY QUALITY: {eq.get('score', '—')}/100 {eq.get('label', 'UNKNOWN')} | SIGNAL RANK: {v3.get('rank_label', 'UNKNOWN')} {v3.get('rank_score', '—')}",
            "ENTRY STRENGTHS: " + ("; ".join(eq.get("strengths", [])) or "None confirmed"),
            "ENTRY RISKS: " + ("; ".join(eq.get("risks", [])) or "None listed"),
            "FAILURE ANALYSIS: " + ("; ".join(fi.get("candidate_contributors", [])) or "Unavailable"),
            "FAILURE TAGS: " + (", ".join(fi.get("tags", [])) or "None"),
            "V3 DISCLAIMER: " + v3.get("disclaimer", "Heuristic analytics only."),
            "",
            "Grade is independent of data completeness; insufficient core evidence is UNGRADED, not F.",
        ]
        self.set_output("\n".join(lines))
        self.show("main")   # the activity log lives on the SIGNAL screen

    def show_journal_analytics(self):
        a = journal_analytics(JOURNAL_FILE)
        dash = lambda v, unit="": "—" if v is None else f"{v}{unit}"
        lines = [
            "MULTI-SESSION JOURNAL ANALYTICS",
            f"Distinct signals: {a['signals']} | Resolved outcomes: {a['resolved']}",
            f"Wins: {a['wins']} | Losses: {a['losses']} | Scratches: {a['scratches']} | Ambiguous: {a['ambiguous']} | Open/unknown: {a['open_or_unknown']}",
            f"Never triggered: {a['no_entry']} | Unresolved at close: {a['unresolved_at_close']}",
            f"Win rate (resolved): {dash(a['win_rate'], '%')}",
            f"Average win: {dash(a['avg_win_r'], 'R')} | Average loss: {dash(a['avg_loss_r'], 'R')}",
            f"Expectancy: {dash(a['expectancy_r'], 'R')}/trade",
            f"Profit factor: {dash(a['profit_factor'])}",
            f"Max drawdown: {dash(a['max_drawdown_r'], 'R')}",
            f"Longest win/loss streak: {a['longest_win_streak']} / {a['longest_loss_streak']}",
            "",
        ]
        lines.extend("- " + n for n in a.get("notes", []))
        self.set_output("\n".join(lines))
        self.show("main")

    def show_report(self):
        if not self.latest_report_text:
            self.set_output("No report.")
            return
        self.set_output(self.latest_report_text)
        self.show("main")

    def clear_signals(self):
        now = _time.time()
        if now - self._clear_armed > 5:
            self._clear_armed = now
            self.set_output(f"Tap CLEAR SIGNALS again to delete all {len(self.signals)} signals.")
            return
        self._clear_armed = 0.0
        with self.lock:
            self.signals = []
            Storage.save_signals(self.signals)
        self.set_output("All signals cleared.")

    def _pick(self):
        txt = self.idx_input.text.strip()
        if not txt.isdigit():
            raise ValueError("Enter signal number")
        i = int(txt)
        if not 1 <= i <= len(self.signals):
            raise ValueError(f"Invalid number (1-{len(self.signals)})")
        return i - 1

    def load_signal_to_form(self):
        try:
            with self.lock:
                index = self._pick()
                s = dict(self.signals[index])
            # Validate a stored record before mutating the form; corrupted records get
            # a specific recoverable message rather than a generic ERROR badge.
            required = ("stock", "direction", "signal_date", "signal_time", "entry", "sl", "t1", "t2")
            missing = [k for k in required if k not in s or s.get(k) in (None, "")]
            if missing:
                raise ValueError("Stored signal is incomplete: missing " + ", ".join(missing))
            if str(s.get("direction","")).upper() not in ("LONG", "SHORT"):
                raise ValueError("Stored signal has invalid direction")
            self.fill_form(s)
            self.show("main")
            self.set_output(f"Loaded {s.get('stock','UNKNOWN')} into form. Ready to validate.")
            if hasattr(self, "header_badge"):
                self.header_badge.update("READY", THEME.get("green", "#047857"))
        except Exception as exc:
            write_crash_log("LOAD ACTIVE SIGNAL", exc)
            self.set_output(f"LOAD SIGNAL ERROR: {friendly_error(exc)}")

    def remove_signal(self):
        try:
            with self.lock:
                s = self.signals.pop(self._pick())
                Storage.save_signals(self.signals)
        except Exception as exc:
            self.set_output(f"Error: {exc}")
            return
        self.set_output(f"Removed {s['stock']}.")

    def save_risk(self):
        text = self.risk_input.text.strip()
        value = 0.0 if not text else safe_float(text, -1.0)
        if value < 0:
            self.set_output("Risk must be positive.")
            return
        self.settings["risk_per_trade"] = value
        save_settings(self.settings)
        self.set_output(f"Risk saved: Rs {value:g}")

    def cycle_policy(self):
        i = POLICIES.index(self.settings["post_t1_policy"])
        self.settings["post_t1_policy"] = POLICIES[(i + 1) % len(POLICIES)]
        save_settings(self.settings)
        p = self.settings["post_t1_policy"]
        self.policy_button.text = f"STOP: {p}"
        self.set_output(f"Post-T1 stop policy = {p}")


if __name__ == "__main__":
    try:
        SignalDoctorApp().run()
    except Exception as exc:
        write_crash_log("APP STARTUP", exc)
        print(f"Crash log: {CRASH_LOG_FILE}")
        raise
