#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="${LEAN:-lean}"
"$lean_bin" --version | grep -F 'version 4.36.0'
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|ofReduceBool)([^[:alnum:]_]|$)' CapacityTermination.lean;then exit 1;fi
"$lean_bin" -DwarningAsError=true CapacityTermination.lean
python3 scripts/verify.py
