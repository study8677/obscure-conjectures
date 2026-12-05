#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
corr=../2026-12-05-quadratic-projector-correction
src=../2026-12-05-order-192-first
lean_bin="${LEAN:-lean}"
"$lean_bin" --version | grep -F 'version 4.36.0'
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|ofReduceBool)([^[:alnum:]_]|$)' RankOneSeparator.lean;then exit 1;fi
"$lean_bin" -DwarningAsError=true RankOneSeparator.lean
python3 "$corr/scripts/fix.py" "$src" "$t"
python3 scripts/quadratic_only.py "$t/roots.cpp" "$t/degrees.cpp"
for a in roots degrees;do g++ -std=c++17 -O3 "$t/$a.cpp" -o "$t/$a";done
"$t/roots" 3 191 > "$t/roots.txt" & a=$!
"$t/degrees" 3 191 > "$t/degrees.txt" & b=$!
wait "$a";wait "$b"
diff -u <(LC_ALL=C sort "$t/roots.txt") <(LC_ALL=C sort "$t/degrees.txt")
grep -h ' quadratic ' "$t/roots.txt" "$corr/CANDIDATES.txt" | LC_ALL=C sort > "$t/inputs.txt"
cmp "$t/inputs.txt" QUADRATIC_CANDIDATES.txt
python3 scripts/verify.py "$t/inputs.txt" > "$t/results.txt"
cmp "$t/results.txt" EXCLUSIONS.txt
if grep -wE 'KEPT|NOT_RANK_ONE' "$t/results.txt";then exit 1;fi
awk '{print $9}' "$t/results.txt" | sort | uniq -c
