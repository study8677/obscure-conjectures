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

from itertools import combinations
from fractions import Fraction as F
weights={w for w in product(range(-1,2),repeat=7) if scalar(w,dots(B,w))==3}
assert len(weights)==56
w=min(weights)
orbit={w}
while True:
 extra={tuple(x[i]-x[j]*A[j][i] for i in range(7)) for x in orbit for j in range(7)}
 if extra<=orbit:break
 orbit|=extra
assert orbit==weights
R=sorted(r for r in roots if scalar(r,w)==1)
assert len(R)==27
G = tuple(tuple(scalar(x,dots(A,y)) for y in R) for x in R)
assert all(sum(row)==18 for row in G)
assert all(sum(G[i][k]*G[k][j] for k in range(27))==6*G[i][j]+8 for i,j in product(range(27),repeat=2))
