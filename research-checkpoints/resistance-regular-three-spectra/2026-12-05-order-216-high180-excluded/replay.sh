#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
python3 scripts/check.py | cmp certificates/RESULTS.txt -
cat certificates/RESULTS.txt
python3 scripts/roots_input.py | python3 scripts/e7-center.py | cmp certificates/E7-CENTER.txt -
grep -F "('max_options', 3)" certificates/E7-CENTER.txt
echo 'Order-216 highs180 spectrum excluded: 180 > (44/3) * 12 = 176.'
