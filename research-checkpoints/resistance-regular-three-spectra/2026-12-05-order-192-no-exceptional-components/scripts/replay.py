from collections import defaultdict,Counter
from itertools import product
from pathlib import Path
from sys import argv
import json

def ip(a,b): return sum(x*y for x,y in zip(a,b))
def inverse(G):
    from fractions import Fraction as F
    M=[[F(x) for x in row]+[F(i==j) for j in range(n)] for i,row in enumerate(G)]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i])
        M[i],M[j]=M[j],M[i]
        k=M[i][i];M[i]=[x/k for x in M[i]]
        for j in range(n):
            if j!=i:
                k=M[j][i];M[j]=[x-k*y for x,y in zip(M[j],M[i])]
    return [row[n:] for row in M]
n=7;G=[[2*(i==j) for j in range(n)] for i in range(n)];e=1
for a in (2,3,1):
    k=0
    for _ in range(a):
        G[k][e]=G[e][k]=-1;k=e;e+=1
A=inverse(G)

def reflect(v,i):
    t=list(v);t[i]-=ip(G[i],v);return tuple(t)
def orb(x):
    Q=[x];seen={x}
    for v in Q:
        for i in range(n):
            t=reflect(v,i)
            if t not in seen:seen.add(t);Q.append(t)
    return seen
W=[orb(tuple(row[k] for row in A)) for k in (5,2)]
assert [len(w) for w in W]==[56,126]
valid=[]
for q in product(range(3),repeat=n):
    if not any(q):continue
    u=ip(q,[ip(row,q) for row in A])
    if 0<u<=3:valid.append(u)
assert sorted(2*u for u in valid)==[3,4]
R=sorted(r for r in W[1] if r[5]==1)
assert len(R)==27
M=[[ip(r,[ip(t,s) for t in G]) for s in R] for r in R]
assert all(v in (0,1,2) for row in M for v in row)
if argv[1:]==['--matrix']:
    print(2,len(R))
    for row in M:print(*map(int,row))
    raise SystemExit

def scaled(v):
    assert all((2*t).denominator==1 for t in v)
    return tuple(int(2*t) for t in v)

def test(mask):
    H=[r for i,r in enumerate(R) if mask>>i&1]
    assert all((m:=sum(M[i][j]==1 for j in range(27) if mask>>j&1))>=12 and m%2==0
               for i in range(27) if mask>>i&1)
    H1=[[ip(t,r) for t in G] for r in H]
    full=[(r,b,r[5],sum(ip(r,h)==1 for h in H1))
          for Q,b in zip(W,(3,2)) for r in sorted(Q)
          if all(ip(r,h) in (0,1) for h in H1)]
    missing=27-len(H)
    weights=Counter((b,2*w) for r,b,w,k in full)
    assert weights==Counter({(3,1):missing,(2,2):missing,(3,3):1})
    twice_cap=sum(b*(2*w) for r,b,w,k in full if w>0)
    assert twice_cap<2*(48-len(H))
    C=[(r,b,w) for r,b,w,k in full if k<=20]
    assert all(2*w==1 if b==3 else w==1 for r,b,w in C)
    targets=scaled([24*A[i][5]-sum(r[i] for r in H) for i in range(n)])
    keys=[scaled(r) for r,_,_ in C]
    T=[[ip(r,[ip(t,s) for t in G]) for s,_,_ in C]for r,_,_ in C]
    def half(lo,hi):
        for N in product(*(range(C[i][1]+1) for i in range(lo,hi))):
            yield tuple(sum(N[i-lo]*keys[i][j] for i in range(lo,hi)) for j in range(n)),N
    mid=len(C)//2
    d=defaultdict(list)
    for q,f in half(0,mid):d[q].append(f)
    cnt=Counter()
    witness=[]
    for q,suf in half(mid,len(C)):
        for pre in d.get(tuple(x-y for x,y in zip(targets,q)),[]):
            s=pre+suf
            cnt['moment']+=1
            if any(T[i][j] not in (0,1) for i,x in enumerate(s) if C[i][1]==2 and x==2
                   for j,y in enumerate(s) if y and i!=j):
                continue
            cnt['double_root']+=1
            pairs=[(i,j) for i,x in enumerate(s) for j in range(i)
                   if x==s[j]==3 and 2*T[i][j]<=-1]
            assert pairs
            witness.append([list(s),list(pairs[0])])
    return dict(low_profiles=len(C),degree29_twice_center_cap=int(twice_cap),moment=cnt['moment'],after_double=cnt['double_root'],last_witness=witness)

O0=list(map(int,Path(argv[1]).read_text().split()))
O=set(O0);assert len(O)==len(O0)
cert=[]
perm=[[R.index(reflect(r,i)) for r in R] for i in range(n) if i!=5]
all_masks=set(O)
for a in sorted(all_masks):
    if a not in O:continue
    Q=[a];O.remove(a)
    for t in Q:
        for p in perm:
            k=sum(1<<p[i] for i in range(27) if t>>i&1)
            assert k in all_masks
            if k in O:O.remove(k);Q.append(k)
    cert.append(dict(mask=a,size=a.bit_count(),orbit=len(Q),**test(a)))
assert len(cert)==7 and sum(x['orbit'] for x in cert)==2692
if argv[2:]==['--emit']:
    print(json.dumps(cert,separators=(',',':')))
else:
    assert cert==json.loads((Path(__file__).parent.parent/'certificates/e7.json').read_text())
    print('2,692 supports in seven orbits; all E7 projection populations excluded.')
