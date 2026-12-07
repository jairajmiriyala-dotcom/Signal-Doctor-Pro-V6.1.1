# Signal Doctor Pro V6.1.1 — build package

This package contains a Flutter Android client, FastAPI backend foundation, SQLite/PostgreSQL-ready data models, and V5.4.18-derived deterministic scoring/pattern functions. The original Kivy source is preserved in `legacy/` with the embedded Firebase web API key removed from this distributable.

## Build status

The current build container has no Flutter SDK, Android SDK, Gradle, Buildozer, or connected Android device. Therefore **no APK has been built or live-tested in this environment**. This package includes a reproducible build workflow and Termux/Ubuntu commands. Do not treat source generation as APK verification.

## Backend (Ubuntu / Termux Ubuntu)

```bash
cd backend
python -m venv .venv
source .venv/bin/activate
pip install -r requirements.txt
cp .env.example .env
uvicorn app.main:app --host 0.0.0.0 --port 8000
```

Open `http://127.0.0.1:8000/docs`. API health: `/api/v1/health`.

## Flutter Android APK

Install Flutter and Android command-line tools in Ubuntu first, accept licenses, and verify `flutter doctor`. Then:

```bash
cd flutter
flutter create --platforms=android --org com.signaldoctorpro .
# Ensure android/app/src/main/AndroidManifest.xml retains the supplied INTERNET permission and dev-only cleartext setting.
flutter pub get
flutter analyze
flutter test
flutter build apk --release --dart-define=SDP_API_URL=http://YOUR_UBUNTU_LAN_IP:8000/api/v1
```

APK output: `flutter/build/app/outputs/flutter-apk/app-release.apk`. For USB/ADB install: `adb install -r build/app/outputs/flutter-apk/app-release.apk`. The phone and Ubuntu host must share a reachable network for the API URL above. Do not use `10.0.2.2` on a physical phone; that address is for the Android emulator.

## APK ZIP inspection / integrity check

```bash
unzip -l build/app/outputs/flutter-apk/app-release.apk
 unzip -t build/app/outputs/flutter-apk/app-release.apk
sha256sum build/app/outputs/flutter-apk/app-release.apk
```

For a deeper Android package audit use `apkanalyzer`, `aapt dump badging`, and `apksigner verify --verbose --print-certs`. Compare package contents and version metadata against this source repository.

## Current implementation boundaries

Implemented in this starter build: Flutter shell/navigation, backend health, signal analysis endpoint using extracted V5.4.18 scoring logic, candlestick pattern endpoint, signal persistence, journal persistence foundation, and an explicit no-model-trained response. Not yet production-complete: Firebase ID-token/App Check enforcement, Upstox live market feed, calibrated trained ML model, full backtesting worker, billing/AdMob, cloud deployment, admin controls, and complete trade lifecycle. These must be implemented and tested before describing V6.1.1 as production-ready.

## Security

Never commit Upstox tokens, Firebase service-account credentials, signing keys, or user data. The Firebase Web API key from the uploaded source is intentionally omitted from this package. Configure secrets via environment variables/secret manager and restrict the Firebase key by API and application. HTTPS is required for production; cleartext traffic is enabled only to allow local LAN development and must be disabled for production.
