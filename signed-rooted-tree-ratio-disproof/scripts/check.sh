#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lean_bin="${LEAN_BIN:-lean}"
v="$("$lean_bin" --version)"
[[ "$v" == *"version 4.36.0"* && "$v" == *"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]] || { echo "$v" >&2; exit 1; }
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp"
for m in Ratios Signatures; do
    "$lean_bin" -DwarningAsError=true -o "$tmp/$m.olean" "$m.lean"
done
"$lean_bin" -DwarningAsError=true AuditRatios.lean
python3 scripts/enumerate.py
