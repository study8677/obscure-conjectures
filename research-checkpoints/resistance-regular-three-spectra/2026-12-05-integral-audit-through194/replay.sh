#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)";trap 'rm -rf "$t"' EXIT
src=../2026-12-05-order-192-first
old=../2026-12-05-order-180-186/replay
cor=../2026-12-05-quadratic-projector-correction
only=../2026-12-05-integral-audit-through87
quad=../2026-12-05-rank-one-quadratic-closure
python3 "$cor/scripts/fix.py" "$src" "$t"
cp "$t/roots.cpp" "$t/qroots.cpp"
cp "$t/degrees.cpp" "$t/qdegrees.cpp"
python3 "$only/scripts/integral_only.py" "$t/roots.cpp" "$t/degrees.cpp"
python3 "$quad/scripts/quadratic_only.py" "$t/qroots.cpp" "$t/qdegrees.cpp"
for x in roots degrees qroots qdegrees;do g++ -O3 -std=c++17 "$t/$x.cpp" -o "$t/$x";done
g++ -O3 -std=c++17 "$old/spectral_candidates.cpp" -o "$t/historical"
g++ -O3 -std=c++17 "$old/spectrum_by_degree_counts.cpp" -o "$t/historical_degree"
for x in roots degrees;do
 "$t/$x" 180 194 | awk '$1=="survivor" && $5=="integer"' | LC_ALL=C sort > "$t/$x.txt"
 cmp "$t/$x.txt" INTEGER_CANDIDATES.txt
done
for x in historical historical_degree;do
 "$t/$x" 180 192 | awk '$1=="survivor" && $5=="integer"' | LC_ALL=C sort > "$t/$x.txt"
 cmp "$t/$x.txt" INTEGER_CANDIDATES.txt
done
for x in qroots qdegrees;do
 "$t/$x" 180 194 | awk '$1=="survivor" && $5=="quadratic"' | LC_ALL=C sort > "$t/$x.txt"
 cmp "$t/$x.txt" QUADRATIC_CANDIDATES.txt
done
awk '$2>=180 && $2<=194' "$quad/QUADRATIC_CANDIDATES.txt" |
 cmp - QUADRATIC_CANDIDATES.txt
python3 "$quad/scripts/verify.py" QUADRATIC_CANDIDATES.txt |
 cmp - QUADRATIC_EXCLUSIONS.txt
if grep -wE 'KEPT|NOT_RANK_ONE' QUADRATIC_EXCLUSIONS.txt;then exit 1;fi
test "$(wc -l < INTEGER_CANDIDATES.txt)" -eq 95
printf '180–194: identical historical integral roster, and all corrected quadratic candidates ultimately excluded\n'
