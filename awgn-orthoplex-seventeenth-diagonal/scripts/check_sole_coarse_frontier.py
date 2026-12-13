#!/usr/bin/env python3
"""Check the coarse arithmetic inventory given the separately proved exclusions."""
from itertools import product
import json
import sys
from pathlib import Path

cut = {(6,0,4),(5,0,5),(6,1,3),(5,1,4),(5,2,3),(4,2,4),(4,3,3),(3,4,3)}
rows = []
for a,b,q in product(range(8), repeat=3):
    h = a+b+q
    if not (10 <= h <= 12 and 2 <= q <= a and a+b < 8):
        continue
    if b == 0 and (q == 2 or a == 7):
        continue
    if h == 10 and (a,b,q) in cut:
        continue
    if a == 6 and h >= 11 and b <= 1:
        continue
    if a == 5 and h >= 11 and b <= 2:
        continue
    rows.append([h,a,b,q])
rows.sort()
assert rows == [[11,4,3,4]]
p = Path(sys.argv[2])
if sys.argv[1] == "--write":
    p.write_text(json.dumps({"scope":"arithmetic only","remaining":rows}, indent=2)+"\n")
elif sys.argv[1] != "--verify" or json.loads(p.read_text()) != {"scope":"arithmetic only","remaining":rows}:
    raise SystemExit("certificate mismatch")
print("PASS: sole residual coarse arithmetic profile (11,4,3,4)")
