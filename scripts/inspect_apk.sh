#!/usr/bin/env bash
set -euo pipefail
APK="${1:?Usage: inspect_apk.sh path/to/app.apk}"
unzip -t "$APK"
unzip -l "$APK"
sha256sum "$APK"
if command -v apksigner >/dev/null 2>&1; then apksigner verify --verbose --print-certs "$APK"; fi
if command -v aapt >/dev/null 2>&1; then aapt dump badging "$APK"; fi
