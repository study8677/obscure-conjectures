from itertools import product
from next1956_projection import model1956,layouts
N=294
lam=(10,10,14,10)
hvals=list(range(1,24,2))
def build(P,sizes):
 V=[m*(28-e)for m,e in zip(sizes,lam)]
 assert sum(V)==1956
 eq=[[r[i+1]for r in P]for i in range(len(V))]
 hs=[[int(r[0]==h)for r in P]for h in hvals]
 frames=[];bs=[]
 for c in product((-1,0,1),repeat=len(V)):
  if not any(c)or next(x for x in c if x)!=1:continue
  norm=sum(n*l*x*x for n,l,x in zip(sizes,lam,c))
  diag=sum(n*l*l*x*x for n,l,x in zip(sizes,lam,c))
  dc=sum(n*x for n,x in zip(sizes,c))
  j=[N*sum(x*t for x,t in zip(c,r[1:]))**2 for r in P]
  frames.extend([j,[-v for v in j]])
  bs.extend([N*(25*norm-diag)+84*dc*dc,N*(diag-7*norm)-588*dc*dc])
 return eq+hs+frames,len(eq)+len(hs),V,bs
def rhs(low,V,bs):
 return V+[low.get(h,0)for h in hvals]+bs
def verify(Y,B,A,E,P):
 assert len(dict(Y))==len(Y)
 assert all(type(i)is int and type(y)is int and 0<=i<len(A) and (i<E or y>=0)for i,y in Y)
 return sum(B[i]*y for i,y in Y)<0 and all(sum(A[i][k]*y for i,y in Y)>=0 for k in range(len(P)))
