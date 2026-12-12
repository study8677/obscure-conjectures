#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
LEAN_BIN="$(command -v "${LEAN_BIN:-lean}")"
"$LEAN_BIN" --version | grep -F 'version 4.36.0' >/dev/null
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
while IFS= read -r module; do
    "$LEAN_BIN" -DwarningAsError=true -o "$tmp/$module.olean" "$module.lean"
done < scripts/modules.txt
"$LEAN_BIN" -DwarningAsError=true Audit.lean
