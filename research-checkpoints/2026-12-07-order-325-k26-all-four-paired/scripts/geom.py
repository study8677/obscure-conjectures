from fractions import Fraction as F
from itertools import product

def energy(M,c):
    n=len(c)
    A=[[*row,y]for row,y in zip(M,c,strict=True)]
    for k in range(n):
        d=A[k][k]
        if d<0:return 'notPSD'
        if not d:
            if any(A[k][j] for j in range(k+1,n+1)):return 'notPSD'
            continue
        A[k]=[x/d for x in A[k]]
        for i in range(n):
            if i!=k:
                t=A[i][k]
                A[i]=[x-t*y for x,y in zip(A[i],A[k],strict=True)]
    return sum(x*a[-1]for x,a in zip(c,A,strict=True))
from geom import energy, F
def eq(n,locs,bits,signs=None):
    k=len(locs)
    def d(i,j):
        if max(i,j)<n:return F(1,4)*int(i==j)+F(1,8)
        if min(i,j)>=n:
            if i==j:return F(5,4)
            return bits(i-n,j-n)
        t=max(i,j)-n
        return F(1 if signs is None else signs[t],4) if min(i,j)==locs[t] else F(0)
    A=[[d(i,j)for j in range(n+k)]for i in range(n+k)]
    return energy(A,[F(1,4)]*n+[F(1,2)]*k)
