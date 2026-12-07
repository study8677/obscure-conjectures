#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp lean/* "$tmp/"
cd "$tmp"
export LEAN_PATH="$tmp"
lean --version | grep -F 'version 4.36.0'
lean -DwarningAsError=true -o LowSpanCodes.olean LowSpanCodes.lean | diff -u "$root/certificates/Lean-replay.txt" -
lean -DwarningAsError=true AuditLowSpan.lean | diff -u "$root/certificates/Lean-audit.txt" -
python3 -BS "$root/scripts/span-census.py" | diff -u "$root/certificates/span-census.txt" -
