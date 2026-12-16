#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
python3 scripts/check_origin.py
exec python3 -u scripts/verify.py --clean "$@"
