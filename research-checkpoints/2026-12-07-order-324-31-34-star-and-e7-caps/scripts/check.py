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
V=tuple(sum(1<<j for j,y in enumerate(R) if scalar(y,dots(A,x))==1)for x in R)
assert all(x.bit_count()==16 for x in V)
for k in (3,5,7):
 for J in combinations(range(27),k):
    omit=bits=0
    for i in J:
        omit|=1<<i
        bits^=V[i]
    assert (omit|bits)!=(1<<27)-1
print('No minimum-cost E7 section has an odd-degree induced subset of order 20,22 or 24.')
for s in range(26,35,2):
 assert 7-F(49,s+1)>5
assert comb(25,2)+9*5+comb(9,2)<(697+3*25)//2
assert 26*8>172
print('Any ordinary star high component has order at most 24.')
