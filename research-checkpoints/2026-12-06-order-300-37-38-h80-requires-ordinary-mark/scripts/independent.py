from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
import sys

def inverse(a):
    n=len(a)
    w=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(a)]
    for k in range(n):
        j=next(i for i in range(k,n) if w[i][k])
        w[k],w[j]=w[j],w[k]
        b=w[k][k]
        w[k]=[v/b for v in w[k]]
        for i in range(n):
            if i!=k:
                b=w[i][k]
                w[i]=[x-b*y for x,y in zip(w[i],w[k])]
    return [row[n:] for row in w]

def det(a):
    n=len(a)
    w=[list(map(F,row)) for row in a]; b=1
    for k in range(n):
        j=next((i for i in range(k,n) if w[i][k]),None)
        if j is None:return 0
        if j!=k:
            w[k],w[j]=w[j],w[k];b=-b
        v=w[k][k];b*=v
        for i in range(k+1,n):
            m=w[i][k]/v
            for l in range(k+1,n):
                w[i][l]-=m*w[k][l]
    return b

lines=[list(map(int,row.split()[1:])) for row in Path(sys.argv[1]).read_text().splitlines() if row.startswith('LATTICE ')]
assert [(a,b) for a in range(6) for b in range(6) if 14*a+16*b==80]==[(0,5)]
assert (F(11,30)-F(3,24))**2>F(14,120)*F(11,30)
assert (F(2,15)+F(2,24))**2>F(14,120)*F(11,30)
assert len(lines)==8 and len({r[0] for r in lines})==8
for code,d,s in lines:
    assert 0<=s<5
    g=[[18*int(i==j) for j in range(5)]for i in range(5)]
    m=[[14*int(i==j) for j in range(6)]for i in range(6)]
    m[5][5]=44
    for k,(i,j) in enumerate(combinations(range(5),2)):
        t=(code>>(2*k))&3
        g[i][j]=g[j][i]=t-4;m[i][j]=m[j][i]=4-5*t
    assert det(g)==d>0
    B=inverse(g)
    assert all((v*d).denominator==1 for row in B for v in row)
    B=[[int(v*d) for v in row]for row in B]
    count=0
    I=[i for i in range(5) if i!=s]
    for v in product(range(-4,2),repeat=4):
        z=[0]*5
        for i,x in zip(I,v):z[i]=x
        b=2*sum(z[i]*B[i][s] for i in I)
        c=sum(z[i]*z[j]*B[i][j] for i in I for j in I)
        for t in range(4,15):
            if (B[s][s]*t+b)*t+c!=12*d:continue
            count+=1;z[s]=t
            for i,x in enumerate(z):m[5][i]=m[i][5]=60*(i==s)-16-5*x
            assert any(det([[m[i][j] for j in S] for i in S])<0
                        for k in range(1,7) for S in combinations(range(6),k) if 5 in S)
    assert count
print('Independent rational replay: the eight lattice survivors all fail the residual Gram test.')
