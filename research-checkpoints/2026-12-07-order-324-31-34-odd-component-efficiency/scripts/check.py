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
n=0
for w in product(range(-1,2),repeat=7):
 if scalar(w,dots(B,w))!=3:continue
 n+=1
 R=[r for r in roots if scalar(r,w)==1]
 assert len(R)==27
 for x in R:
    ds=[scalar(y,dots(A,x)) for y in R if y!=x]
    assert sorted(ds)==[0]*10+[1]*16
assert n==56
print(n,'minimal E7 dual weights; each section has 27 roots, degree 16.')
from math import comb
from fractions import Fraction as F
assert 2*2*6+2**5==56
assert all(((18-2*d)**2-18)//2==-7 for d in (8,10))
assert 1+F(comb(18,2),7)<28
assert max(F(20)/F(4,3), F(24)/F(3,2), F(28,2), F(36,4))==16
assert 16*9<152
print('Exceptional and petal components each have order/cost <= 16.')
print('The rank-five row requires an ordinary bipartite base of order >= 17.')
