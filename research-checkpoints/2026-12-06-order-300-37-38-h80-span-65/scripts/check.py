from pathlib import Path
from itertools import product
from functools import cache
from collections import Counter,defaultdict
from fractions import Fraction as F
import json,sys
A=json.loads((Path(sys.argv[1])/'input.json').read_text())
@cache
def blocks(D):
    s=len(D);H=sum(D)
    if not D:return ()
    if all(d%2==0 for d in D):
        if s==1:return (('A',D,0,0),) if D[0]>=14 else ()
        return (('O',D,H//2,0),) if 2*max(D)<=H else ()
    if not all(d%2 for d in D):return ()
    if s==1:return (('O',D,H,0),)
    if s<3 or 15 in D:return ()
    return tuple(('O',D,H-2*z,z) for z in range(s//2,H//3+1)
                 if H-2*z>=max(D) and sum(min(d,z) for d in D)>=3*z)
@cache
def partitions(D):
    if not D:return {()}
    out=set()
    for mask in range(1<<(len(D)-1)):
        U=(D[0],)+tuple(D[i+1]for i in range(len(D)-1)if mask>>i&1)
        W=tuple(D[i+1]for i in range(len(D)-1)if not mask>>i&1)
        for g in blocks(U):
            for p in partitions(W):out.add(tuple(sorted((g,)+p)))
    return out
def rank(C):
    typ,D,t,z=C
    return D[0]//2+1 if typ=='A' else len(D)+t-1
def center(C):
    typ,D,t,z=C
    return F(1) if typ=='A' else F(len(D)*t,len(D)+t)
@cache
def moments(C):
    typ,D,t,z=C
    if typ=='A':return {(F(0),F(0)),(F(1),F(1)),(F(D[0]//2+1,4),F(1,2))}
    s=len(D);n=s+t;S=set()
    maxd=4 if n<=16 else 3
    if D[0]%2==0:mind=2
    else:mind=1 if sum(D)-3*z else 3
    for a,b,c in product(range(maxd+1),repeat=3):
        if a+b+c>maxd or a>s or b+c>t or (c and a<mind):continue
        q=F(a+b+c)-F((a-b+c)**2,n)
        if q<=3:S.add((q,F(t*a+s*(b-c),n)))
    return S
@cache
def combine(P):
    if not P:return {(F(0),F(0))}
    return {(a+x,b+y)for a,b in moments(P[0]) for x,y in combine(P[1:]) if a+x<=3}
hist=Counter();keep=defaultdict(list);rank66=[]
for v in A['major_multisets'].values():
 for item in v:
    D=tuple(item['major_weights'])
    P=partitions(D)
    hist['input']+=len(P)
    for p in sorted(P):
        if all(c[0]=='A' for c in p):hist['all_attached']+=1;continue
        r=sum(map(rank,p))
        if r>66:hist['span']+=1;continue
        if r==66:
            u=F(15,2)-sum(map(center,p))
            vals=sorted((a,b) for a,b in combine(p) if (3-a)*u==(1-b)**2)
            if not vals:
                hist['rank66_no_low']+=1
                continue
            rank66.append((p,vals))
        keep[D].append(p);hist['r'+str(r)]+=1
assert len(keep)==18 and not rank66
assert hist['input']==293 and hist['all_attached']==1
assert hist['span']==52 and hist['rank66_no_low']==7
assert sum(len(x) for x in keep.values())==233 and hist['r65']==7
out={','.join(map(str,D)):P for D,P in keep.items()}
assert json.loads(json.dumps(out))==json.loads((Path(sys.argv[1])/'remaining.json').read_text())
print('293 abstract component rows; 233 remain; 18 large-weight multisets remain; high-root rank <=65.')
