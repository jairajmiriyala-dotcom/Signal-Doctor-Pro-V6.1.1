from fastapi import FastAPI
from fastapi.middleware.cors import CORSMiddleware
from app.config import settings
from app.db.database import Base, engine
from app.db import models
from app.api.routes import router
Base.metadata.create_all(bind=engine)
app=FastAPI(title=settings.app_name,version=settings.app_version,description="Signal Doctor Pro V6.1.1 backend")
origins=[x.strip() for x in settings.cors_origins.split(',') if x.strip()]
app.add_middleware(CORSMiddleware,allow_origins=origins,allow_credentials=True,allow_methods=["GET","POST","PUT","PATCH","DELETE"],allow_headers=["Authorization","Content-Type","X-Firebase-AppCheck"])
app.include_router(router,prefix="/api/v1")
@app.get("/")
def root(): return {"name":settings.app_name,"version":settings.app_version,"docs":"/docs"}
