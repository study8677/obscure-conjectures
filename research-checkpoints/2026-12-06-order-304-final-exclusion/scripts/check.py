import json,sys
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
from marks import model
base=Path(__file__).resolve().parents[1]/'certificates'
n,d,h,a,b,c,H=304,35,36,6,28,38,172
mult=(6,51,246)
assert sum(mult)==n-1
assert sum(m*r for m,r in zip(mult,(a,b,c)))==d*(n-H)+h*H
assert sum(m*r*r for m,r in zip(mult,(a,b,c)))==d*(d+1)*(n-H)+h*(h+1)*H
upper=c*H*(n-H)//n
assert upper==2838 and upper//H==16 and h-15==21
z=F(b*c,n)
D=lambda x:x*x+x-(b+c)*x+b*c-z
assert z==F(7,2) and (D(d),D(h))==(F(21,2),F(33,2))
def cap(x,y,e):
    return max(t for t in range(min(x,y)+1) if (t+(b+c-x-y)*e-z)**2<=D(x)*D(y))
assert (cap(h,h,1),cap(h,h,0))==(26,20)
assert (cap(d,h,1),cap(d,h,0))==(21,16)
assert (cap(d,d,1),cap(d,d,0))==(18,14)
C=(a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))
assert h**3+3*h*h-C==837
def modes():
 for k in range(1,16,2):
  for A in range(1,(38-k)//2+1):
   B=38-k-A
   if B>28:continue
   pp=range((A-1)//2+1) if A%2 and A<=21 else (0,)
   qq=range((B-1)//2+1) if B%2 and B<=21 else (0,)
   for p in pp:
    for q in qq:yield A,B,p,q,0,k
L=[(tuple(r),v) for r,v in map(json.loads,(base/'witnesses.jsonl').read_text().splitlines())]
assert [r for r,v in L]==list(modes())
counts=Counter()
for r,dual in L:
    A,B,E,N=model(*r)
    counts[r[-1]]+=1
    if not N:
        assert not dual
        continue
    assert len(dict(dual))==len(dual)
    assert all(type(i) is int and type(v) is int and 0<=i<len(B) and (i<E or v>=0) for i,v in dual)
    assert sum(v*B[i] for i,v in dual)<0
    assert all(sum(v*A[i][j] for i,v in dual)>=0 for j in range(N))
assert sum(counts.values())==526
out={'ordinary_marked_modes_by_mixed_degree':dict(sorted(counts.items())),'exact_exclusions':526,'remaining_ordinary_marked_modes':0}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert json.loads(json.dumps(out))==json.loads((base/'certificate.json').read_text())
