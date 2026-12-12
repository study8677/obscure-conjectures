#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$src"
lean=${LEAN_BIN:-lean}
if [[ "$lean" == */* ]]; then lean=$(realpath "$lean"); else lean=$(command -v "$lean"); fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir "$tmp/lean" "$tmp/out"
cp "$src"/foundation/*.lean "$src"/lean/*.lean "$tmp/lean/"
python3 "$src/scripts/build_foundation.py" "$tmp/lean" "$tmp/out" "$lean" AuditProgress
LEAN_PATH="$tmp/out" "$lean" --root="$tmp/lean" -DwarningAsError=true "$tmp/lean/AuditProgress.lean"
