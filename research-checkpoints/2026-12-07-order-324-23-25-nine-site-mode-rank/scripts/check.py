"""Verify the excess and mode-count screen on the leaf-packing survivor census."""
import json,runpy
from pathlib import Path
from collections import Counter
from hashlib import sha256

P=Path(__file__).resolve().parents[1]
R=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-critical-leaf-packing/scripts/check.py'))['S']

def cap(v,k):
    t=13 if v>=26 else 14
    return k if t<k<=17 else t if k>=t else t-1

def maxedges(a,b,p,k,E):
    d=min(b,cap(a+b,k))
    if p==0:return a*min(7,d)
    return max((j*d+9*q+8*(a-j-q) for j in range(min(a,p)+1) for q in range(a-j+1)
                if (q==0 or p>j) and 9*max(0,j+q-p)<=E),default=0)

assert maxedges(4,30,0,12,9)==28
assert maxedges(4,30,1,12,3)==36
assert maxedges(4,30,2,16,7)==48
bad=[z for z in R if z[0]<=8 and z[3]>maxedges(z[0],z[1],z[2],z[4],z[3]-z[1])]
C=Counter(a for a,b,p,N,k in bad)
out=dict(input=len(R),excluded=len(bad),remaining=len(R)-len(bad),
         exclusions_by_smaller_side=dict(sorted((str(a),n) for a,n in C.items())),
         excluded_sha256=sha256(json.dumps(sorted(bad),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: degree-nine incidence rank and exact edge caps')
