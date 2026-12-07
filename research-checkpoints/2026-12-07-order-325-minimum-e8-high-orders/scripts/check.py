from fractions import Fraction as F
from itertools import combinations,product
from collections import Counter
from math import isqrt
def dot(x,y):return sum(a*b for a,b in zip(x,y))
P=(2,2,0,0,0,0,0,0)
R={tuple(a if k==i else b if k==j else 0 for k in range(8))
   for i,j in combinations(range(8),2)for a,b in product((-2,2),repeat=2)}
R|={z for z in product((-1,1),repeat=8)if z.count(-1)%2==0}
R=sorted(x for x in R if dot(x,P)==4)
assert len(R)==56
rev=lambda x:tuple(a-b for a,b in zip(P,x))
pairs=[(x,rev(x)) for x in R if x<rev(x)]
assert len(pairs)==28 and all(dot(x,rev(x))==-4 for x in R)
assert {q for pair in pairs for q in pair}==set(R)
for omitted in range(28):
    H=[x for i,(x,y) in enumerate(pairs) if i!=omitted]
    flips=[sum(dot(x,y)==4 for y in H)%2 for x in H]
    assert sum(flips)%2==0
    H=[rev(x)if f else x for x,f in zip(H,flips)]
    G=[[dot(x,y)//4 for y in H]for x in H]
    assert all(sum(row)==18 for row in G)
    assert all(sum(G[i][k]*G[k][j]for k in range(27))==6*G[i][j]+8
               for i,j in product(range(27),repeat=2))
print("27 high roots: all 28 even switches have rank seven")
for k in (2,4):
    actual=Counter()
    for x,_ in pairs:
        V=(2*(x[0]-x[1]),)+tuple(2*a for a in x[2:])
        for I in product(range(7),repeat=k):
            a=1
            for i in I:a*=V[i]
            actual[tuple(sorted(I))]+=a
    diag=[2]+[1]*6
    expected={}
    for i in range(7):
        if k==2:expected[(i,i)]=16*6*diag[i]
        else:
            expected[(i,i,i,i)]=256*3*diag[i]**2
            for j in range(i+1,7):expected[(i,i,j,j)]=256*6*diag[i]*diag[j]
    assert {x:v for x,v in actual.items()if v}==expected

def divisors(n):
    n=abs(n)
    return {d for i in range(1,isqrt(n)+1)if n%i==0 for d in (i,n//i)}

def rational_roots(coefs):
    q=coefs[:]
    vals=set()
    while len(q)>1 and q[-1]==0:
        q.pop()
        vals.add(F(0))
    for a in divisors(q[-1]):
        for b in divisors(q[0]):
            for h in (-1,1):
                s=F(h*a,b)
                t=F(0)
                for c in q:t=t*s+c
                if not t:vals.add(s)
    return vals

ok=set()
for k in range(29):
    cs=[28,-8*k,k*k-4*k,-2*k*k+24*k,k*k-12*k]
    for s in rational_roots(cs):
        t=(7*s*s+k*(1-s))/6
        if t>=0 and t+s*s/2<=3:
            ok.add((k,s,t+s*s/2))
wanted={(0,F(0),F(0)),(1,F(-1),F(2)),(1,F(1,2),F(1,2)),
        (7,F(1,2),F(1)),(12,F(0),F(2)),(21,F(3,2),F(2)),
        (27,F(3,2),F(3,2)),(28,F(2),F(2))}
assert ok==wanted
assert all(k>=14*s for k,s,n in ok if (k,s)!=(1,F(1,2)))
print("28 high roots: even moments and rational-root bounds imply degree twelve")
