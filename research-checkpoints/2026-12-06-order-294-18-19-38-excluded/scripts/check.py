from fractions import Fraction as F
from itertools import combinations
from math import gcd
def rank(A):
    p=0
    for j in range(len(A[0])):
        k=next((i for i in range(p,len(A))if A[i][j]),None)
        if k is None:continue
        A[p],A[k]=A[k],A[p]
        v=A[p][j]
        for i in range(p+1,len(A)):
            t=A[i][j]
            if t:
                r=[v*x-t*y for x,y in zip(A[i],A[p])]
                g=gcd(*r)
                A[i]=[x//g for x in r]if g else r
        p+=1
    return p
ij=list(combinations(range(5),2))
counts={}
for mask in range(1<<len(ij)):
    A=[[2*int(i==j)for j in range(5)]for i in range(5)]
    for b,(i,j) in enumerate(ij):
        A[i][j]=A[j][i]=(mask>>b)&1
    r=rank(A)
    counts[r]=counts.get(r,0)+1
    assert r>=4
print('All 5-vertex Gram ranks:',sorted(counts.items()))
H,n=38,294
need=(3*(n-H)-12*H)//2
assert need==156
assert F(8*8,8+8)>3
R=2*(96-21)-12*9
assert R==42 and 6*(12-6)+1<R
for m in (7,9):
    k=19-m
    T=F(102)-F(k,2)
    R=T-m*(m-1)//2-k*(k-1)//2
    assert R>min(m,9) and k-2<=10
assert 3*12+5*(38-16)<need
assert 2*3*10+5*(38-20)<need
assert 3*10+5*(38-14)<need
assert all(5*(38-s)>=need-3*10 and 38-s-(need-3*10+4)//5<3 and (38-s)%8 for s in (10,12))
assert 38-(need+4)//5==6 and 38%8
print('Required singleton lows',need,'; leaf cap per mark 5 ; exceptional coloop cap 3')
print('All exceptional-component cases contradict the high count or singleton bound.')
print('Order 294, degree 18/19, 38 highs excluded.')
