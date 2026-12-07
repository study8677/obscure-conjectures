from math import comb
from itertools import product
from fractions import Fraction as F
B=[[24,12,16,8,18,12,6],[12,7,8,4,9,6,3],
    [16,8,12,6,12,8,4],[8,4,6,4,6,4,2],[18,9,12,6,15,10,5],
    [12,6,8,4,10,8,4],[6,3,4,2,5,4,3]]
E={(0,1),(0,2),(2,3),(0,4),(4,5),(5,6)}
A=[[2 if i==j else -int(tuple(sorted((i,j))) in E)for j in range(7)]for i in range(7)]
assert all(sum(A[i][k]*B[k][j]for k in range(7))==2*(i==j)for i,j in product(range(7),repeat=2))
dots=lambda X,y:tuple(sum(a*b for a,b in zip(row,y))for row in X)
scalar=lambda x,y:sum(a*b for a,b in zip(x,y))
roots={tuple(int(i==j)for i in range(7))for j in range(7)}
while True:
 extra={tuple(a-d*(i==j)for i,a in enumerate(x))for x in roots for j,d in enumerate(dots(A,x))}
 if extra<=roots:break
 roots|=extra
assert len(roots)==126

def invert(B):
    M=[[F(x) for x in row]+[F(i==j) for j in range(len(B))] for i,row in enumerate(B)]
    for i in range(len(B)):
        t=next((k for k in range(i,len(B)) if M[k][i]),None)
        if t is None:return None
        M[t],M[i]=M[i],M[t]
        d=M[i][i]
        M[i]=[x/d for x in M[i]]
        for j in range(len(B)):
            if j!=i:
                a=M[j][i]
                M[j]=[x-a*y for x,y in zip(M[j],M[i])]
    return tuple(tuple(M[i][len(B):]) for i in range(len(B)))

# Evaluations of a norm-two dual vector against the simple roots
# are integral and each in [-2,2]. Every such vector is a root.
W={w for w in product(range(-2,3),repeat=7) if scalar(w,dots(B,w))==4}
assert W=={dots(A,r) for r in roots}
p=min(roots)
w=dots(A,p)
orb={p}
while True:
    extra={tuple(a-d*(i==j) for i,a in enumerate(x))
           for x in orb for j,d in enumerate(dots(A,x))}
    if extra<=orb:
        break
    orb|=extra
assert orb==roots

S=sorted(r for r in roots if scalar(r,w)==1)
assert len(S)==32
G=[[scalar(r,dots(A,s)) for s in S] for r in S]
assert all(row.count(-1)==1 and row.count(1)==15 and row.count(0)==15 for row in G)
pairs=[(i,row.index(-1)) for i,row in enumerate(G) if i<row.index(-1)]
assert len(pairs)==16 and len(set(sum((list(x) for x in pairs),[])))==32
adj=[sum(1<<j for j,g in enumerate(row) if g==1) for row in G]

from math import lcm
cache={}
kept=ranked=0
for bits in product(range(2),repeat=16):
    J=[pair[x] for pair,x in zip(pairs,bits,strict=True)]
    mask=sum(1<<j for j in J)
    ds=[(adj[j]&mask).bit_count() for j in J]
    if any(d<6 or d%2 for d in ds):
        continue
    kept+=1
    basis=[]
    for i in J:
        T=basis+[i]
        z=invert([[G[j][k] for k in T] for j in T])
        if z is None:
            continue
        basis=T
        inv=z
        if len(basis)==7:
            break
    if len(basis)<7:
        continue
    ranked+=1
    key=tuple(basis)
    if key not in cache:
        den=lcm(*(v.denominator for row in inv for v in row))
        U=[[int(v*den) for v in row] for row in inv]
        E=[[sum(G[i][basis[j]]*U[j][k] for j in range(7))
            for k in range(7)] for i in range(32)]
        bad_patterns=[]
        for b in product((0,1),repeat=7):
            q=scalar(b,dots(U,b))
            s=sum(dots(U,b))
            if q>3*den or q>=s:
                continue
            ev=dots(E,b)
            bad_patterns.append(sum(1<<i for i,x in enumerate(ev) if x not in (0,den)))
        cache[key]=bad_patterns
    assert all(mask&bad for bad in cache[key])
assert (kept,ranked,len(cache))==(5376,5364,278)
print(len(W),len(S),kept,ranked,len(cache))
print('All projected bit columns of squared norm at most 3 satisfy q >= s.')
