import re
import sys
from pathlib import Path
assert 70*5**4==43750<67517
T=[0,0,0,0]
for fn in sys.argv[1:]:
    row=Path(fn).read_text().strip()
    x=re.fullmatch(r"bases=(\d+); exact exclusions=(\d+); residual=(\d+); branch nodes=(\d+)",row)
    assert x,row
    for i,y in enumerate(x.groups()):T[i]+=int(y)
b,e,r,n=T
assert b==e==4096 and r==0
print(f"bases={b}; exact exclusions={e}; residual={r}; branch nodes={n}")
