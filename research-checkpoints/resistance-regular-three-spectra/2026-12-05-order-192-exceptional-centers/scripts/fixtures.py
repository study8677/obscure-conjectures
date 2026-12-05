from itertools import product
from pathlib import Path
from sys import argv

def ip(a,b): return sum(x*y for x,y in zip(a,b))
# E8 inverse Cartan in the 2,4,1 arm ordering; verify it against G.
n=8
G=[[int(i==j)*2 for j in range(n)] for i in range(n)]
end=1
for arm in (2,4,1):
    k=0
    for i in range(arm):
        G[k][end]=G[end][k]=-1;k=end;end+=1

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
A=inverse(G)
assert all(x>0 and x.denominator==1 for row in A for x in row)
assert [[ip(row,col) for col in zip(*A)] for row in G]==[[int(i==j) for j in range(n)] for i in range(n)]
A=[[int(z) for z in row] for row in A]
R={tuple(int(i==j) for j in range(n)) for i in range(n)}
P=list(R)
for v in P:
    for i in range(n):
        a=list(v);a[i]-=ip(G[i],v);a=tuple(a)
        if a not in R:R.add(a);P.append(a)
assert len(P)==240 and all(ip(v,[ip(g,v) for g in G])==2 for v in P)
CENTERS=[]
def go(Q,norm):
    i=len(Q)
    if i==8:
        if norm:
            S=sorted(r for r in P if ip(Q,r)==1)
            CENTERS.append((Q,norm,S))
        return
    for x in range(5):
        z=norm+x*x*A[i][i]+2*x*ip(Q,A[i][:i])
        if z>8:break
        go(Q+[x],z)
go([],0)
assert [(k,len(S)) for _,k,S in CENTERS]==[(8,56),(2,56),(8,0),(6,54),(4,64)]
if argv[1:]==['--matrices']:
    for Q,norm,S in CENTERS:
        if norm<4 or not S:continue
        print(norm,len(S))
        for r in S:print(*[ip(r,[ip(t,s) for t in G]) for s in S])
else:
    Q,_,S=next(c for c in CENTERS if c[1]==6)
    fixture=Path(argv[1]).read_text().splitlines()
    masks=[int(x.split()[1],16) for x in fixture if x.startswith('12-core ')]
    assert len(masks)==2
    for mask in masks:
        C=[s for i,s in enumerate(S) if mask>>i&1]
        mm=[[ip(t,s) for t in G] for s in C]
        D=[{j for j,p in enumerate(mm) if ip(r,p)==1} for r in C]
        assert len(C)==27 and {len(v) for v in D}=={16}
        single={k:[] for k in (1,2)}
        for r in sorted(R):
            k=ip(Q,r)
            if k not in (1,2):continue
            V={j for j,g in enumerate(mm) if ip(r,g) in (0,1)}
            if len(V)==26:
                single[k].append(next(iter(set(range(27))-V)))
                continue
            # Repeatedly remove all vertices that cannot belong to any
            # induced min-degree-12 subset.
            while V:
                W={i for i in V if len(D[i]&V)>=12}
                if W==V:break
                V=W
            assert not V
        for v in single.values():assert sorted(v)==list(range(27))
    print('Five dominant centers; norm-six positive projection pairs indexed by missing high rows.')
