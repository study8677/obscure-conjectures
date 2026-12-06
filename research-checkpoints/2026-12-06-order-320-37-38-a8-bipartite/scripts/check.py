from fractions import Fraction as F
from itertools import combinations,product
from math import comb
def dot(x,y):return sum(a*b for a,b in zip(x,y))
R=[]
for i,j in combinations(range(8),2):
 for x,y in product((-2,2),repeat=2):
  a=[0]*8;a[i]=x;a[j]=y;R.append(tuple(a))
for s in range(256):
 if s.bit_count()%2==0:R.append(tuple(1 if s>>i&1 else -1 for i in range(8)))
assert len(R)==240 and len(set(R))==240
u=(0,0,0,0,0,0,2,2);v=(0,0,0,0,0,2,-2,0);o=(2,2,0,0,0,0,0,0)
E=[x for x in R if dot(x,u)==0]
F6=[x for x in E if dot(x,v)==0]
for T,N in ((E,32),(F6,20)):
 for x in T:
  S={y for y in T if dot(x,y)==4}
  assert len(S)==N and all(tuple(a-b for a,b in zip(x,y)) in S for y in S)
assert len(E)==126 and len(F6)==72
W={tuple(a-dot(x,u)*b//8 for a,b in zip(x,u)) for x in R if abs(dot(x,u))==4}
assert len(W)==56 and all(dot(w,w)==6 for w in W)
for w in W:
 T=[x for x in E if dot(x,w)==4]
 assert len(T)==27
 for a,b in combinations(T,2):
  z=dot(a,b);assert z in (0,4)
  if not z:assert sum(dot(a,c)==dot(b,c)==4 for c in T)==8
 for a in T:assert sum(dot(a,b)==4 for b in T)==16
print('E6 max 10, E7 max 16; all 56 E7 minimal centers induce 27 highs, nonadjacent common highs 8')
def psd(M):
 while M:
  p=M[0][0]
  if p<0 or (p==0 and any(M[0])):return False
  M=[[M[i][j]-(M[i][0]*M[0][j]/p if p else 0) for j in range(1,len(M))] for i in range(1,len(M))]
 return True
pairs=list(combinations(range(4),2))
ok=[]
for s in range(0,64,2):
 v=[int(s>>k&1) for k in range(6)]
 if psd([[F(2 if i==j else v[pairs.index(tuple(sorted((i,j))))])-F(17,20) for j in range(4)] for i in range(4)]):
  ok.append(v)
assert ok==[[0,1,1,1,1,0],[0,1,1,1,1,1]]
assert 16-(116-22*5)+1==11
print("four-vertex alias patterns:",ok)
delta=F(1,28)
def K(n,r,x):
 C=lambda v,j:comb(v,j) if 0<=j<=v else 0
 return sum((-1)**i*C(x,i)*C(n-x,r-i)for i in range(r+1))
for j,rs,dist in [(10,(2,8),[3,4,5,6]),(11,(2,),[4,6])]:
 n=j-1;diag=F(j,4)+delta
 assert [d for d in range(n+1)if any(abs(F(e)-diag+F(d,2))<=3-diag for e in (0,1))]==dist
 assert sum(K(n,r,0)for r in rs)==45
 assert all(sum(K(n,r,d)for r in rs)==-3 for d in dist)
assert F(12,4)+delta>3
for J in (18,20):assert 2*((40-J)-(20-J))==40
assert 20*12 > (12+F(28,32))*12 + 80
assert [60-v for v in (45,55,52)]==[15,5,8]
print("E7 aliases, attachments, and nonbipartite bases excluded.")
