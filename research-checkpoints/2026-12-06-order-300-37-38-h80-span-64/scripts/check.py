from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
import json,sys
from moments import rank,center,combine
p=Path(sys.argv[1])

def cls(y):
    n=y.numerator*y.denominator
    p=2;r=1
    while p*p<=n:
        e=0
        while n%p==0:n//=p;e^=1
        if e:r*=p
        p+=1
    return r*n

def solve(W):
    A=[list(map(F,row)) for row in W];n=len(A)
    for k in range(n):
        j=next((i for i in range(k,n) if A[i][k]),None)
        if j is None:return None
        A[k],A[j]=A[j],A[k]
        a=A[k][k];A[k]=[x/a for x in A[k]]
        for i in range(n):
            if i!=k and (a:=A[i][k]):A[i]=[x-a*y for x,y in zip(A[i],A[k])]
    return [r[-1] for r in A]

def feasible(A,U,B):
    n=len(A)
    eq=[[1]*n+[220]]
    b=[p[1] for p in A]
    if len(set(b))!=1:eq.append(b+[B])
    else:assert sum(b[:1])*220==B
    # Each row coefficient dot x <= final entry.
    a=[(1-b)**2/U for _,b,_ in A];t=[t for _,_,t in A]
    upper=[a+[34+4*U/5],t+[34],[-x for x in a]+[-10-4*U],[-x for x in t]+[-10]]
    upper += [[-int(i==j) for j in range(n)]+[0] for i in range(n)]
    count=0
    for I in combinations(upper,n-len(eq)):
        count+=1
        x=solve(eq+list(I))
        if x is None:continue
        if all(sum(v*y for v,y in zip(row,x))<=row[-1] for row in upper):
            return True,count
    return False,count

def test(row):
    U=F(15,2)-sum(map(center,row))
    B=220-40*U
    assert U>0
    L=defaultdict(list);zeros=[]
    def tau(a,b):return 3-a-(1-b)**2/U
    for a,b in combine(row):
        t=tau(a,b)
        if t==0:zeros.append((a,b,t))
        if t>0:L[cls(t)].append((a,b,t))
    tally=Counter();lt=[]
    for k,pts in sorted(L.items()):
        A=sorted(pts+zeros)
        Y=sorted({b for a,b,t in A})
        if not 220*Y[0]<=B<=220*Y[-1]:
            tally['mean']+=1;continue
        q=lcm(*(b.denominator for b in Y)); bb=B*q
        if bb.denominator!=1:
            tally['denominator']+=1;continue
        Z=[int(q*b) for b in Y];g=gcd(*(z-Z[0] for z in Z));assert g or bb==220*Z[0]
        if g and (int(bb)-220*Z[0])%g:
            tally['congruence']+=1;continue
        if 220*max(t for a,b,t in A)<10:
            tally['transverse']+=1;continue
        missing=False
        for i,c in enumerate(row):
            if c[0]!='A':continue
            aa=F(c[1][0]//2+1,4);bb=F(1,2)
            if not any((a+aa,b+bb,tau(a+aa,b+bb)) in A for a,b in combine(row[:i]+row[i+1:])):
                missing=True;break
        if missing:
            tally['missing_half']+=1;continue
        ok,n=feasible(A,U,B)
        assert not ok
        lt.append([k,len(A),n])
        tally['frame_box']+=1
    assert sum(tally.values())==len(L)
    return {'components':row,'classes':len(L),'reasons':dict(tally),'frame_checks':lt}

base=json.loads((p/'input.json').read_text());kept={};out=[]
for D,rows in base.items():
    for C in rows:
        row=tuple((typ,tuple(a),t,z) for typ,a,t,z in C)
        r=sum(map(rank,row))
        if r==65:out.append(test(row))
        else:kept.setdefault(D,[]).append(row)
assert len(out)==7
assert sum(len(rows) for rows in kept.values())==226
assert len(kept)==18
assert max(sum(map(rank,p)) for X in kept.values() for p in X)==64
record={'rank65_checks':out,'remaining_abstract_rows':kept}
print(json.dumps(record,sort_keys=True,indent=2))
if len(sys.argv)>2:
    assert json.loads((p/'certificate.json').read_text())==json.loads(json.dumps(record))
