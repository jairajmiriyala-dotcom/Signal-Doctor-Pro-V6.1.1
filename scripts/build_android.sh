#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../flutter"
if [ ! -f android/gradlew ]; then
  manifest_backup="$(mktemp)"
  cp android/app/src/main/AndroidManifest.xml "$manifest_backup"
  flutter create --platforms=android --org com.signaldoctorpro .
  cp "$manifest_backup" android/app/src/main/AndroidManifest.xml
  rm -f "$manifest_backup"
fi
flutter pub get
flutter analyze
flutter test
flutter build apk --release --dart-define="SDP_API_URL=${SDP_API_URL:-http://10.0.2.2:8000/api/v1}"
