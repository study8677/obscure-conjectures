import re
import sys
from pathlib import Path

totals = [0,0,0,0]
for fn in sys.argv[1:]:
    row = Path(fn).read_text().strip()
    m = re.fullmatch(r"bases=(\d+); exact exclusions=(\d+); residual=(\d+); branch nodes=(\d+)",row)
    assert m, (fn,row)
    for j,x in enumerate(m.groups()):
        totals[j] += int(x)
b,e,r,n = totals
assert b == e == 1826 and r == 0
print(f"bases={b}; exact exclusions={e}; residual={r}; branch nodes={n}")
