from itertools import product
from next1960_projection import model
N=294
sizes=(22,20,48,32)
row_sum=(12,10,14,10)
hvals=list(range(1,24,2))
P,V=model((2,2),(2,2))
assert len(P)==45
assert all((P,V)==model(a,b) for a,b in product(((2,2),(4,)),repeat=2))
eq=[[r[i+1]for r in P]for i in range(4)]
hs=[[int(r[0]==h)for r in P]for h in hvals]
frames=[]; fs=[]
for c in product((-1,0,1),repeat=4):
 if not any(c)or next(x for x in c if x)!=1:continue
 norm=sum(n*l*x*x for n,l,x in zip(sizes,row_sum,c))
 diag=sum(n*l*l*x*x for n,l,x in zip(sizes,row_sum,c))
 dc=sum(n*x for n,x in zip(sizes,c))
 j=[N*sum(x*t for x,t in zip(c,r[1:]))**2 for r in P]
 frames.extend([j,[-v for v in j]])
 fs.extend([N*(25*norm-diag)+84*dc*dc,N*(diag-7*norm)-588*dc*dc])
A=eq+hs+frames
E=len(eq)+len(hs)
def rhs(low):
 return V+[low.get(h,0)for h in hvals]+fs
def verify(Y,B):
 assert len(dict(Y))==len(Y)
 assert all(type(i)is int and type(y)is int and 0<=i<len(A) and (i<E or y>=0)for i,y in Y)
 return sum(B[i]*y for i,y in Y)<0 and all(sum(A[i][k]*y for i,y in Y)>=0 for k in range(len(P)))
