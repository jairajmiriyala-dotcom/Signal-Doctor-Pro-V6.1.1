from pydantic_settings import BaseSettings, SettingsConfigDict

class Settings(BaseSettings):
    app_name: str = "Signal Doctor Pro API"
    app_version: str = "6.1.1"
    database_url: str = "sqlite:///./signal_doctor_v611.db"
    upstox_access_token: str = ""
    firebase_project_id: str = ""
    cors_origins: str = "http://localhost"
    model_path: str = "./model_registry/active_model.joblib"
    model_config = SettingsConfigDict(env_file=".env", extra="ignore")

settings = Settings()
