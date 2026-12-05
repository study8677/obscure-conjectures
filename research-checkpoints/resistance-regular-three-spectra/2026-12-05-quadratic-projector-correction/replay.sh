#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="${LEAN:-lean}"
"$lean_bin" --version | grep -F 'version 4.36.0'
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|ofReduceBool)([^[:alnum:]_]|$)' ProjectorSign.lean;then exit 1;fi
"$lean_bin" -DwarningAsError=true ProjectorSign.lean
python3 scripts/verify_sign.py
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
python3 scripts/fix.py ../2026-12-05-order-192-first "$t"
for n in roots degrees;do
  g++ -std=c++17 -O3 "$t/$n.cpp" -o "$t/$n"
  "$t/$n" 192 203 > "$t/$n.log"
done
cmp "$t/roots.log" CANDIDATES.txt
diff -u <(LC_ALL=C sort "$t/roots.log") <(LC_ALL=C sort "$t/degrees.log")
grep '^order ' "$t/roots.log"
