"""Verify exact level-nine negative-mark duals without a numerical solver."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from collections import Counter
import json,runpy,sys
root=Path(__file__).resolve().parents[1]
prior=root.parent/'2026-12-07-order-324-41-43-six-side-first-screen'
sys.path.insert(0,str(prior/'scripts'))
Q=runpy.run_path(str(prior/'scripts/check.py'),run_name='__six_replay__')
targets=Q['final']
def cols(s,N,k,p,g):
    t=6;v=s+t;D=F(36,5)-F(6*s,v)
    low=2-p;Ysafe=low>=g
    A0=set()
    for a,b,c,d in product(range(5),repeat=4):
        m=a+b+c+d
        if m>4 or (d and Ysafe) or (b and c<low) or (d and a<low):continue
        A=a-b;B=c-d;e=m-F((A-B)**2,v);x=1-F(6*A+s*B,v)
        if x*x<=D*(4-e):A0.add((1,A,B,-e,-x*x,b))
    U=187-2*N+9*v-5*D
    V=41*D+F(5,9)*D*D-(172-N)
    return sorted(A0),(152,s*k-N,6*(45-k)-N,-U,-V,s-14 if k==9 and p==0 else 0)
keys={(s,N,k,p,g) for s,mode,N,k,f,g,p,tag in targets if k==9}
assert len(keys)==8 and all(p==0 and g==2 for s,N,k,p,g in keys)
assert (15+2+(15*2+6-1)//6)>21
W=json.loads((root/'certificates/neg_duals.json').read_text())
assert len(W)==8 and {tuple(k)for k,w in W}==keys
for key,w in W:
    A,b=cols(*key)
    assert len(w)==6 and all(type(x)is int for x in w) and min(w[3:])>=0
    dot=lambda v:sum(x*y for x,y in zip(w,v,strict=True))
    assert all(dot(a)<=0 for a in A) and dot(b)>0
    print(key,'exact dual margin',dot(b))
remaining=Counter(k for s,mode,N,k,f,g,p,tag in targets if (s,N,k,p,g)not in keys)
assert remaining=={10:1892,11:31}
print('PASS: all 21 level-nine cases excluded; remaining parity-tagged profiles',dict(remaining))
