from rank_three import *
from fractions import Fraction as F
from math import lcm
def lattice(E,e):
    M=[list(map(F,row+[p])) for row,p in zip(E,e)]
    k=len(E[0]);i=0
    def bad(row):
        d=lcm(*(v.denominator for v in row))
        z=[int(v*d) for v in row];g=reduce(gcd,z[:-1],0)
        return z[-1]%(g or 1)!=0 if g else z[-1]!=0
    if any(bad(x) for x in M):return True
    for j in range(k):
        s=next((s for s in range(i,len(M)) if M[s][j]),None)
        if s is None:continue
        M[i],M[s]=M[s],M[i];u=M[i][j]
        M[i]=[x/u for x in M[i]]
        for z,row in enumerate(M):
            if z==i or not row[j]:continue
            u=row[j];M[z]=[x-u*y for x,y in zip(row,M[i])]
            if bad(M[z]):return True
        i+=1
        if i==len(M):break
    return any(bad(row) for row in M)
def cliques(t,ty,pp,S,L):
    n,l,h,a,b,c,_,_,_,_=t;g=gcd(n,b*c)
    diag=tuple((n*(d*d+(1-b-c)*d+b*c)-b*c)//g for d in (l,h))
    Q=[[set(pair(n,b,c,d,e,diag[i],diag[j],g)) for j,e in enumerate((l,h))] for i,d in enumerate((l,h))]
    p,q,v=pp;aa,bb,cc=map(diag.__getitem__,ty)
    M=((aa,p,q),(p,bb,v),(q,v,cc));J=adj(M)
    de=dot(M[0],(J[0][0],J[1][0],J[2][0]))
    def compatible(k,j):
        u=S[k];w=S[j]
        x=sum(dot(row,w[1:])*y for row,y in zip(J,u[1:]))
        return not x%de and x//de in Q[u[0]][w[0]]
    base={i for i,x in enumerate(L) if x}
    W={j for j in range(len(S)) if j not in base and all(compatible(j,k) for k in base)}
    G={j:{k for k in W if k!=j and compatible(j,k)} for j in W}
    def bk(r,p,x):
        if not p and not x:yield tuple(sorted(r|base));return
        u=max(p|x,key=lambda k: len(p&G[k]))
        for v in sorted(p-G[u]):
            yield from bk(r|{v},p&G[v],x&G[v])
            p.remove(v);x.add(v)
    yield from bk(set(),W,set())
