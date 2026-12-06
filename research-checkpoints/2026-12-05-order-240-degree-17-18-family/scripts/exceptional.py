from root_data import root_data,dot,matvec,low_dual
from itertools import product
from math import comb,isqrt
import json,sys
A,scale,H,_=root_data(7)
Y=low_dual(A,scale,H)
assert len(Y)==183
S=json.load(open(sys.argv[1]))
assert [(v['n'],v['orbit']) for v in S]==[(21,360),(21,720),(24,45),(27,1),(22,40),(22,1),(23,10)]
for q in S:
    n,orbit,R=q['n'],q['orbit'],q['roots']
    data=[matvec(A,r) for r in R]
    E=[{i for i,x in enumerate(data) if dot(r,x)==1} for r in R]
    assert all(len(v) in (12,14,16) for v in E)
    bad=next(((i,j,len(E[i]&E[j])) for i in range(n) for j in range(i)
              if len(E[i]&E[j])>(10 if i in E[j] else 6)),None)
    if bad:
        print(n,orbit,'already fails high codegree',bad)
        continue
    M=set()
    for y in Y:
        p=[dot(r,y) for r in R]
        if any(w not in (0,1) for w in p):continue
        m=frozenset(i for i,w in enumerate(p) if w)
        if m and all(len(E[i]&m)<=6 for i in m):M.add(m)
    fail=[]
    for i,neigh in enumerate(E):
        k=18-len(neigh)
        T=80-k//2
        e=sum(len(neigh&E[j]) for j in neigh)//2
        p=[len(neigh&m) for m in M if i in m]
        if not p:
            fail.append((i,'no mixed mask'));continue
        u=min(k*max(p),sum(min(k,10-len(neigh&E[j])) for j in neigh))
        bound=e+min(u+comb(k,2),(u+6*k)//2,6*k)
        if bound<T:fail.append((i,bound,T))
    assert fail
    print(n,orbit,'fails local triangle bound',fail[0])
A,scale,H,R=root_data(8)
dirs=[]
for k in product(*(range(1+isqrt(12*scale//H[i][i])) for i in range(8))):
    if dot(k,matvec(H,k))==12*scale:dirs.append(k)
assert dirs==[(0,0,0,0,1,0,0,0)]
for k in dirs:
    U=[r for r in R if dot(k,r)==1]
    V=[matvec(A,r) for r in U]
    E=[{j for j,v in enumerate(V) if dot(r,v)==1} for r in U]
    assert all(len(s)==12 for s in E)
    seen={0};pending=[0]
    for i in pending:
        for j in E[i]-seen:seen.add(j);pending.append(j)
    assert len(seen)==len(U)==48
    print('E8 norm 12: slice of 48 roots is connected and 12-regular')
assert 48 not in [4+32*j for j in range(8)]
