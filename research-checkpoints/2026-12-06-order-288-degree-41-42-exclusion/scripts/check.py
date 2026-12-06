from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
import ast
n,H,c=288,124,44
data=Path('certificates/input.txt').read_text().strip()
modes=ast.literal_eval(data[data.index(' modes [')+7:])
modes=[(k,A,B) for k,A,B,ts in modes if A not in (5,6,7)]
assert all(A<=4 and B>=8 for k,A,B in modes)
assert [(A,B)for k,A,B in modes if k==24]==[(2,18)]
assert min(k for k,A,B in modes)==24 and all(k==24 and A==2 for k,A,B in modes if B==18)
fixed={j:min(k-26 for k,A,B in modes if B==j)*j for j in set(B for k,A,B in modes) if j!=18}
assert fixed=={8:48,9:54,10:40,11:44,12:24,13:26,14:28,15:0,16:0,17:0}
cut=c*H*(n-H)//n
H24_min=(26*H-cut+1)//2
assert (H24_min+17)//18==4 and H//18==6
def parts(left,limit,slack):
    if left==0:
        yield ()
    else:
        for w in sorted(fixed):
            if limit<=w<=left and fixed[w]<=slack:
                for p in parts(left-w,w,slack-fixed[w]):yield (w,)+p

C={U:list(parts(H-18*U,0,cut-26*H+36*U))for U in range(4,7)}
assert C=={4:[],5:[(17,17)],6:[(8,8),(16,)]}
assert {(A,B)for k,A,B in modes if B==17}=={(1,17)}
assert {(A,B)for k,A,B in modes if B in (16,18)}=={(2,16),(2,18)}
assert {(A,B)for k,A,B in modes if B==8}=={(4,8)}
assert 5+45-5//2+2*17>68
print('degree-count ledger',C,'only six 18-hosts and one 16-host survive')

def square(x):
    return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator

def root(x):
    assert square(x)
    return F(isqrt(x.numerator),isqrt(x.denominator))

@lru_cache(None)
def sf(n):
    f=2;out=1
    while f*f<=n:
        r=0
        while n%f==0:
            n//=f;r^=1
        if r:out*=f
        f+=1
    return out*n
def squareclass(x):
    return sf(x.numerator)*sf(x.denominator) if x else 0

def partsizes(left,k,lo=2):
    if k==0:
        if left==0:yield ()
    else:
        for x in range(lo,left+1):
            for t in partsizes(left-x,k-1,x):yield (x,)+t

def shapes(q):
    o=set()
    for x in partsizes(7,q):
        for j in range(q):o.add(tuple(sorted((s,9*s-int(i==j))for i,s in enumerate(x))))
    return sorted(o)

# For each component a type tracks integer lift support K and signed coordinate sums.
lifts=[(K,A,B)for K in range(4)for A in range(K+1)for B in range(-(K-A),K-A+1,2)]

def cliques(g):
    def R(C,P,X):
        if not P and not X:
            yield tuple(C);return
        u=max(P|X,key=lambda u:len(P&g[u]))
        for v in sorted(P-g[u]):
            yield from R(C+[v],P&g[v],X&g[v])
            P.remove(v);X.add(v)
    return R([],set(range(len(g))),set())

def inconsistent(A,b):
    M=[list(map(F,row))+[F(y)]for row,y in zip(A,b)]
    nr=len(M);nc=len(M[0])-1;p=0
    for j in range(nc):
        u=next((i for i in range(p,nr)if M[i][j]),None)
        if u is None:continue
        M[p],M[u]=M[u],M[p]
        v=M[p][j]
        M[p]=[z/v for z in M[p]]
        for i in range(p+1,nr):
            if M[i][j]:
                f=M[i][j];M[i]=[a-f*b for a,b in zip(M[i],M[p])]
        p+=1
    return any(not any(r[:-1]) and r[-1] for r in M)

for q in (1,2,3):
    tally=[]
    for shape in shapes(q):
        BB=[u+v for u,v in shape]
        rhs=tuple(c*F(u*v,u+v)-2*v for u,v in shape)
        Q=n*c-c*c*sum(F(u*v,u+v)for u,v in shape)
        groups=defaultdict(set);checked=0
        for types in product(lifts,repeat=q):
            K=sum(t[0]for t in types)
            if K>3:continue
            s=tuple(A-B for _,A,B in types)
            rho=tuple(F(v*A+u*B,u+v)for (u,v),(_,A,B)in zip(shape,types))
            norm=3-K+sum(F(x*x,j)for x,j in zip(s,BB))
            assert norm>0
            if q==1:
                # Every residual would have to be zero.
                continue
            if q==2:
                assert Q>0 and not square(norm/Q)
                checked+=1
                continue
            assert Q>0
            p=c*(1-sum(rho))
            G=norm-p*p/Q
            if G<0:continue
            cls=squareclass(G)
            t=root(G/cls) if cls else F(0)
            for sign in (-1,1)if cls else (1,):
                groups[cls].add((s,rho,p,t*sign))
        if q==3:
            for cls,Y in groups.items():
                if not cls:continue # rank two requires some nonzero perpendicular component
                types=sorted(Y|groups.get(0,set()))
                g=[set()for _ in types]
                for i,(x,_,p,u)in enumerate(types):
                    for j,(y,_,p0,v)in enumerate(types[:i]):
                        residue=p*p0/Q+cls*u*v-sum(F(e*f,B)for e,f,B in zip(x,y,BB))
                        if residue.denominator==1:g[i].add(j);g[j].add(i)
                for clique in cliques(g):
                    V=[types[i]for i in clique]
                    if not min(t[-1]for t in V)<=0<=max(t[-1]for t in V):continue
                    if any(not min(t[1][i]for t in V)*(n-H)<=rhs[i]<=max(t[1][i]for t in V)*(n-H) for i in range(q)):continue
                    A=[list(x)for x in zip(*[[1,*t[1],t[-1]]for t in V])]
                    assert inconsistent(A,[n-H,*rhs,0])
                    checked+=1
        tally.append((shape,Q,checked))
    print('component count',q,'exactly rejected',tally)
print('EXCLUDED')
