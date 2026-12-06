from fractions import Fraction as F
from itertools import product,combinations
from math import isqrt
from collections import Counter
from common import read,verify

def square(x): return x>=0 and isqrt(x.numerator)**2==x.numerator and isqrt(x.denominator)**2==x.denominator
def rt(x):return F(isqrt(x.numerator),isqrt(x.denominator))
def d(x,y):return F(sum(i*j for i,j in zip(x,y)),6)+F(sum(x)*sum(y),12)
def cliques(g):
 def R(C,P,X):
  if not P and not X:yield tuple(C);return
  u=max(P|X,key=lambda u:len(P&g[u]))
  for v in sorted(P-g[u]):
   yield from R(C+[v],P&g[v],X&g[v])
   P.remove(v);X.add(v)
 return R([],set(range(len(g))),set())
ledger=read('four-*.jsonl',lambda x:(F(x[0]),tuple(x[1])))
assert len(ledger)==662
S={}
Z=[]
for x in product(range(-1,5),repeat=4):
 q=4-d(x,x)
 if q<0:continue
 if not q:Z.append((x,F(0)));continue
 k=next((k for k in S if square(q/k)),q)
 S.setdefault(k,[]).extend((x,s*rt(q/k)) for s in (-1,1))
print('classes',len(S),Counter(len(v)for v in S.values()),'zero',len(Z),flush=True)
G=[[5 if i==j else -1 for i in range(4)]for j in range(4)]
ix=[(i,j)for i in range(4)for j in range(i,4)]
b=[124,170,*([0]*4),*(260*G[i][j]for i,j in ix),0]
rem=0
for k,X in S.items():
 V=X+Z
 g=[set()for _ in V]
 for a,c in combinations(range(len(V)),2):
  x,s=V[a];y,t=V[c]
  if (d(x,y)+k*s*t).denominator==1:g[a].add(c);g[c].add(a)
 n=ok=0
 for I in cliques(g):
  n+=1
  T=[(1,0,x,F(0))for x in G]+[(0,1,*V[i])for i in I]
  A=list(zip(*[(l,h,*x,*(x[i]*x[j]for i,j in ix),s)for l,h,x,s in T]))
  verify(A,b,4,ledger.pop((k,I)))
  ok+=1
 print(k,len(V),n,ok,flush=True)
 rem+=ok
assert not ledger and rem==662
print('Four high types: all 662 exact clique certificates checked.')
