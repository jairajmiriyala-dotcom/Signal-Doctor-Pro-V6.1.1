from fastapi import APIRouter, HTTPException
from uuid import uuid4
from app.schemas import SignalFeatures, PatternRequest
from app.core.legacy_engine import evaluate_signal, candle_pattern_engine, breakout_strength_engine
from app.config import settings
from app.db.database import SessionLocal
from app.db.models import Signal, Prediction, JournalTrade
from sqlalchemy import select

router = APIRouter()
@router.get("/health")
def health(): return {"status":"ok", "version":settings.app_version, "probability_model":"NOT_CONFIGURED"}
@router.post("/signals/analyze")
def analyze(payload: SignalFeatures):
    result = evaluate_signal(payload.features | {"direction":payload.direction})
    result["symbol"] = payload.symbol
    result["score_semantics"] = "HEURISTIC_QUALITY_SCORE_NOT_WIN_PROBABILITY"
    return result
@router.post("/patterns/detect")
def patterns(payload: PatternRequest):
    return {"candlestick":candle_pattern_engine(payload.candles,payload.direction), "breakout":breakout_strength_engine(payload.candles,payload.direction)}
@router.post("/signals")
def create_signal(payload: dict):
    required=("symbol","direction","entry","stop_loss","target1")
    if any(k not in payload for k in required): raise HTTPException(422,"Missing required signal fields")
    sid=uuid4().hex
    row=Signal(id=sid,symbol=str(payload['symbol']).upper(),direction=str(payload['direction']).upper(),entry=float(payload['entry']),stop_loss=float(payload['stop_loss']),target1=float(payload['target1']),target2=payload.get('target2'),raw_text=payload.get('raw_text'))
    with SessionLocal() as db: db.add(row); db.commit()
    return {"id":sid,"status":"RECEIVED"}
@router.get("/signals")
def list_signals(limit:int=100):
    with SessionLocal() as db:
        rows=db.scalars(select(Signal).order_by(Signal.created_at.desc()).limit(min(max(limit,1),500))).all()
        return [{"id":r.id,"symbol":r.symbol,"direction":r.direction,"entry":r.entry,"stop_loss":r.stop_loss,"target1":r.target1,"target2":r.target2,"status":r.status,"created_at":r.created_at} for r in rows]
@router.post("/predictions/estimate")
def estimate(payload: dict):
    # Never fabricate probabilities: require a trained, validated model registry entry.
    return {"status":"MODEL_NOT_TRAINED","t1_probability":None,"t2_probability":None,"sl_probability":None,"message":"Train and validate a leakage-safe model before enabling probabilities."}
@router.get("/ml/status")
def ml_status(): return {"status":"NOT_TRAINED","active_model":None,"probabilities_enabled":False}
@router.get("/journal/trades")
def journal():
    with SessionLocal() as db:
        rows=db.scalars(select(JournalTrade).order_by(JournalTrade.created_at.desc()).limit(500)).all()
        return [{"id":r.id,"signal_id":r.signal_id,"outcome":r.outcome,"entry_price":r.entry_price,"exit_price":r.exit_price,"realized_r":r.realized_r,"notes":r.notes} for r in rows]
@router.post("/journal/trades")
def add_trade(payload:dict):
    tid=uuid4().hex
    row=JournalTrade(id=tid,signal_id=str(payload['signal_id']),entry_price=float(payload['entry_price']),outcome=str(payload.get('outcome','OPEN')),notes=payload.get('notes'))
    with SessionLocal() as db: db.add(row); db.commit()
    return {"id":tid,"status":"saved"}
