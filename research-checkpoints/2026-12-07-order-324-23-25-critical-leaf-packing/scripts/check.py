"""Check the critical-degree leaf packing in the repacked largest-host census."""
import json,runpy,sys,subprocess
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

P=Path(__file__).resolve().parents[1]
R=runpy.run_path(str(P.parent/'2026-12-07-order-324-23-25-global-repacking/scripts/check.py'))['S']

def upper(n,a,b):
    v=a+b
    L=4 if v>=26 else 5
    D=F(12)-F(a*b,v)
    assert D>0
    residual=4-L+F(L*L,v)
    charge=F(L*a,v)**2/D
    if n<L-1 or residual<charge:return 0
    def forbid(j):
        return 1+j-F(L*L,v)+2*charge-residual>1
    if forbid(0):return 1
    if forbid(1):return n//(L-1)
    if forbid(2):return n*(n-1)//((L-1)*(L-2))
    return 103

T=[r for r in R if r[0]==3]
W=sorted({(b,N) for a,b,p,N,k in T})
assert all(17<=b<=61 and b<=N<=69 for b,N in W)
assert all(0<=k<64 and 0<=p<=3 for _,_,p,_,k in T)
with TemporaryDirectory() as tmp:
    exe=Path(tmp)/'modes'
    subprocess.run(['g++','-std=c++17','-O2',str(P/'scripts/modes.cpp'),'-o',str(exe)],check=True)
    def run(pairs):
        data=''.join(f'{b} {N}\n' for b,N in pairs).encode()
        return {(b,N):mask for b,N,*mask in (map(int,s.split()) for s in subprocess.check_output([str(exe)],input=data).splitlines())}
    D=run(W)
    assert run([(17,17),(17,51),(18,54)])=={(17,17):[0]*4,(17,51):[0,0,0,1<<17],(18,54):[0]*4}
assert sorted(D)==W

def shapeok(u,v,c,a,b,p,k,t):
    A=u+c-9+F(u,8)+F(c,7)
    B=v+c-9+F(v,8)+F(c,7)
    det=A*B-F(c*c,49)
    mode=1 if det<0 else (1+(det>0) if A+B>0 else 0)
    if mode!=p:return False
    return all(d<t or (d>t and d==k) or (d==t and t<=k<=t+upper(n,a,b))
               for n,d in ((u,u+c),(v,v+c)))

def ok(z):
    a,b,p,N,k=z
    t=13 if a+b>=26 else 14
    if a==3:return bool(D[b,N][p]&(1<<k))
    if a==2:
        c=N-b
        return 1<=c<=b and any(shapeok(d-c,N-d-c,c,a,b,p,k,t)
            for d in range(c,min(17,b)+1) if d<=N-d<=min(17,b))
    if t<k<=17 or N<=a*(t-1):return True
    if k<t:return False
    q=N-a*(t-1)
    n=next((n for n in range(t+1) if upper(n,a,b)>=k-t),None)
    if n is None or q*n>b:return False
    return N<=a*b-q*n*(a-1)

S=[z for z in R if ok(z)]
out=dict(input=len(R),remaining=len(S),excluded=len(R)-len(S),
         exclusions_by_smaller_side=dict(sorted((str(a),n) for a,n in
               (Counter(z[0] for z in R)-Counter(z[0] for z in S)).items())),
         remaining_sha256=sha256(json.dumps(sorted(S),separators=(',',':')).encode()).hexdigest())
assert out==json.loads((P/'certificates/census.json').read_text()),out
print(out)
print('PASS: critical site leaf-packing exclusions')
