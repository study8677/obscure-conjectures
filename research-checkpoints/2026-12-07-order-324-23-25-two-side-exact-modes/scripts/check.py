"""Exact sign test for the two-dimensional Schur complement."""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
import json,runpy,sys
P=Path(__file__).resolve().parents[1]
old=P.parent/'2026-12-07-order-324-23-25-largest-host-screen'
sys.path.insert(0,str(old/'scripts'))
Q=runpy.run_path(str(old/'scripts/check.py'),run_name='__host_replay__')
def modes(n1,n2,c):
    a=n1+c-9+F(n1,8)+F(c,7)
    b=n2+c-9+F(n2,8)+F(c,7)
    z=F(c,7)
    det=a*b-z*z
    if det<0:return 1
    return (2 if det else 1)if a+b>0 else 0
@lru_cache(None)
def shapes(b,N,p):
    c=N-b
    if not 1<=c<=b:return ()
    return tuple((d1-c,N-d1-c,c)for d1 in range(c,min(23,b)+1)
                 if d1<=N-d1<=min(23,b) and modes(d1-c,N-d1-c,c)==p)
R=Q['result'];T=[r for r in R if r[0]==2]
left=[r for r in T if shapes(r[1],r[3],r[2])]
c={'two_side_input':len(T),'excluded':len(T)-len(left),'two_side_remaining':len(left),
   'mode_counts':dict(Counter(str(r[2])for r in left)),'all_remaining':len(R)-len(T)+len(left)}
assert c==json.loads((P/'certificates/census.json').read_text())
print(c)
print('PASS: 5,499 two-side tuples excluded by exact host inertia')
