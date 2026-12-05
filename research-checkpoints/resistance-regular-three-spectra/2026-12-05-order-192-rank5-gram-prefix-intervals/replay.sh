#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="../2026-12-05-order-192-first/gram_frames.cpp"
lean_bin="${LEAN:-lean}"
"$lean_bin" --version | grep -F 'version 4.36.0'
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|ofReduceBool)([^[:alnum:]_]|$)' GramProjectionInterval.lean;then exit 1;fi
"$lean_bin" -DwarningAsError=true GramProjectionInterval.lean
python3 scripts/verify.py
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
python3 scripts/make_gram_prefix.py "$src" "$t/prefix.cpp"
g++ -std=c++17 -O3 "$src" -o "$t/original"
g++ -std=c++17 -O3 "$t/prefix.cpp" -o "$t/prefix"
python3 scripts/compare.py "$t/original" "$t/prefix" FIXTURES.sha256
