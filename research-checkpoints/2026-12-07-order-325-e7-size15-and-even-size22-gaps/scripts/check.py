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

from itertools import combinations
from collections import Counter
hist=Counter()
for kept in combinations(range(16),15):
    for J in product(*(pairs[i] for i in kept)):
        mask=sum(1<<j for j in J)
        ds=[(adj[j]&mask).bit_count() for j in J]
        if any(d<6 or d%2 for d in ds):
            continue
        basis=[]
        for i in J:
            T=basis+[i]
            if invert([[G[j][k] for k in T] for j in T]) is not None:
                basis=T
        hist[len(basis)]+=1
assert hist=={6:32}
print('rank histogram among 15-root candidates',sorted(hist.items()))

def comp(n,k):
    if k==1:
        yield (n,)
        return
    for i in range(n+1):
        for q in comp(n-i,k-1):
            yield i,*q

P=list(combinations(range(4),2))
count=0
for c in comp(5,6):
    omitted=[sum(n for n,J in zip(c,P,strict=True) if i in J) for i in range(4)]
    D=[8-n for n in omitted]
    if any(d%2 or d<=0 for d in D):
        continue
    count+=1
    assert sum(D)==22 and min(D)<=4
    # Each hub meets all three degree-four leaves. A hub of degree
    # less than three is already impossible; a hub of degree four
    # must additionally meet a degree-two leaf and then fails.
    assert min(D)==4 and (min(D)+2-2)<6
assert count==24
print('labeled hub-pair count vectors ruled out',count)
