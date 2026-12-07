from app.core.legacy_engine import evaluate_signal, candle_pattern_engine
def test_invalid_price_is_no_trade():
    r=evaluate_signal({"price":0})
    assert r["action"]=="NO TRADE" and r["score_is_probability"] is False
def test_missing_evidence_is_ungraded():
    r=evaluate_signal({"price":100,"direction":"LONG"})
    assert r["grade"]=="UNGRADED"
def test_pattern_requires_candles():
    assert candle_pattern_engine([],"LONG")["status"]=="INSUFFICIENT_CANDLES"
