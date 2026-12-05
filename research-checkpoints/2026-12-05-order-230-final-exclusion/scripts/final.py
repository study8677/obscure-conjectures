"""Exact low-projection and triangle-count exclusion of both populations."""
from root_data import root_data,matvec,dot,low_dual
from itertools import combinations
from math import comb
import json,sys
A,scale,H,_=root_data(7)
Y=low_dual(A,scale,H)
assert len(Y)==183
cases=json.load(open(sys.argv[1]))
assert [(q['n'],q['orbit']) for q in cases]==[(21,360),(21,720),(24,45),(23,10)]
for q in cases:
    n,orbit,R=q['n'],q['orbit'],q['roots']
    if n==23:continue  # The only population using 23 also requires the excluded 24.
    S=[matvec(A,r) for r in R]
    E=[{i for i,s in enumerate(S) if dot(r,s)==1} for r in R]
    masks=set()
    for v in Y:
        p=[dot(r,v) for r in R]
        if any(w not in (0,1) for w in p):continue
        m=frozenset(i for i,w in enumerate(p) if w)
        if m and all(len(E[i]&m)<=9 for i in m):masks.add(m)
    M=sorted(masks,key=lambda m:tuple(sorted(m)))
    assert len(M)=={360:6,720:12,45:3}[orbit]
    if (n,orbit) in {(21,360),(24,45)}:
        dead=[]
        for i,neigh in enumerate(E):
            k=21-len(neigh)
            e=sum(len(neigh&E[j]) for j in neigh)//2
            T=(243-k)//2
            allowed=[len(neigh&m) for m in M if i in m]
            assert allowed
            c=k*max(allowed)
            c=min(c,sum(min(k,13-len(neigh&E[j])) for j in neigh))
            U=e+min(c+comb(k,2),(c+9*k)//2,9*k)
            if U<T:dead.append((i,U,T))
        assert dead
        print(n,orbit,'local triangle obstruction at',len(dead),'vertices; first:',dead[0])
        continue
    assert n==21 and orbit==720 and all(len(N)==12 for N in E)
    rows=[];target=[];labels=[]
    def row(v,b,label):rows.append(v);target.append(b);labels.append(label)
    for i in range(n):
        x=[int(i in m) for m in M]
        row(x,9,('mixed upper',i))
        row([-e for e in x],-9,('mixed lower',i))
    for i,j in combinations(range(n),2):
        row([int(i in m and j in m) for m in M],(13 if i in E[j] else 9)-len(E[i]&E[j]),('codegree upper',i,j))
    for i in range(n):
        e=sum(len(E[i]&E[j]) for j in E[i])//2
        v=[len(E[i]&m) if i in m else 0 for m in M]
        row([-x for x in v],-max(117-e-36,2*(117-e)-81),('mixed triangles lower',i))
        row(v,117-e,('mixed triangles upper',i))
    w=json.load(open(sys.argv[2]))
    assert len(w)==len(rows) and all(type(x) is int and x>=0 for x in w)
    value=dot(target,w)
    coeff=[dot(col,w) for col in zip(*rows)]
    assert value==-65 and all(c>=0 for c in coeff)
    print(n,orbit,'exact separating inequality:',coeff,'<=',value)
    for j,z in enumerate(w):
        if z:print(z,labels[j],target[j])
print('Order 230: both populations impossible.')
