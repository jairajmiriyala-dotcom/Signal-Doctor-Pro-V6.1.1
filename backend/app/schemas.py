from pydantic import BaseModel, Field
from typing import Any
class SignalFeatures(BaseModel):
    symbol: str = "UNKNOWN"
    direction: str = "LONG"
    features: dict[str, Any] = Field(default_factory=dict)
class PatternRequest(BaseModel):
    direction: str = "LONG"
    candles: list[dict[str, Any]]
class HealthResponse(BaseModel):
    status: str
    version: str
