"""Exact negative-Schur tests using unions of nonhub neighborhoods."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement,combinations
from collections import Counter
from pathlib import Path
import runpy,json
@lru_cache(None)
def relaxed(s,N,pi,H,low,ms,D):
    q=len(H);d0=q+1+(pi-q-1)%2
    missed=q*s-sum(H)
    maxpen=min((9-d0)*ms+2*min(missed,q*ms), (9-q)*ms+missed-D)
    total=9*s-N
    bounds=[(max(0,ms+y-s),min(ms,y),y)for y in H]
    for i in range(9):
        z=F(-i,16)
        h=0
        for a,b,y in bounds:
            h+=max((a+z*(y-a))**2,(b+z*(y-b))**2)/(y-9)
        m=(1-z*z)*maxpen+z*z*total+h
        if m<F(D*D,9*len(low)-D):return True
    return False
@lru_cache(None)
def block(s,N,k,p,mode):
    ranks=Counter()
    for seq in combinations_with_replacement(range(2-p,min(s,36,45-k)+1,2),6):
        if sum(seq)!=N:continue
        H=tuple(x for x in seq if x>=10)
        L=tuple(x for x in seq if x<=9)
        h=len(H)
        if h>mode or (h==mode and 9 in L):continue
        if h<mode:return True,ranks
        cut=False
        for count in range(1,len(L)+1):
          for S in set(combinations(L,count)):
            D=sum(S)
            if all(relaxed(s,N,p,H,S,m,D) for m in range(max(S),min(D,s)+1)):
                ranks[count]+=1;cut=True;break
          if cut:break
        if not cut:return True,ranks
    return False,ranks
root=Path(__file__).resolve().parents[1]
old=root.parent/'2026-12-07-order-324-41-43-six-side-hub-inertia'
Q=runpy.run_path(str(old/'scripts/check.py'),run_name='__main__')
known={tuple(z[0])for z in Q['R']}
rows=[z for z in Q['target'] if z[3]==10 and tuple(z[:7])not in known]
assert len(rows)==933
out=[]
for s,mode,N,k,f,g,p,tag in rows:
    flag,c=block(s,N,k,p,mode)
    if not flag:out.append([[s,mode,N,k,f,g,p],{str(x):u for x,u in c.items()}])
assert out==json.loads((root/'certificates/union-results.json').read_text())
assert len(out)==12
print('PASS: 12 additional profiles excluded; 921 level-ten profiles remain')
