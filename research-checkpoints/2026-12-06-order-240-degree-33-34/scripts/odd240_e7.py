from root_data import root_data,matvec,dot
from collections import Counter
from math import isqrt
A,sc,H,R=root_data(7)
V=[matvec(A,r) for r in R]
limit=sc*17*28
stat=Counter();out=[]
def rec(k,q):
 i=len(k)
 if i==7:
  if q%sc:return
  z=q//sc
  sizes=[n for n in range(14,29,2) if 15*n<=z<=17*n and z%2==0]
  if not sizes or any(x%sc for x in matvec(H,k)):return
  stat['directions']+=1
  level={i:dot(k,r) for i,r in enumerate(R)}
  B={i for i,t in level.items() if t in (15,17)}
  F={15:sum(level[i]==15 for i in B),17:sum(level[i]==17 for i in B)}
  opts=[(n-(z-15*n)//2,(z-15*n)//2) for n in sizes]
  opts=[(a,b) for a,b in opts if a<=F[15] and b<=F[17]]
  if not opts:return
  stat['slice count']+=1
  E={i:{j for j in B if dot(R[i],V[j])==1} for i in B}
  P=B.copy()
  while 1:
   Q={i for i in P if len(E[i]&P)>=level[i]-2}
   if Q==P:break
   P=Q
  F={15:sum(level[i]==15 for i in P),17:sum(level[i]==17 for i in P)}
  opts=[(a,b) for a,b in opts if a<=F[15] and b<=F[17]]
  if opts:stat['core']+=1;out.append((k,len(P),opts))
  return
 M=sum(k[j]*H[i][j] for j in range(i))
 for x in range(1+isqrt((limit-q)//H[i][i])):
  z=q+2*M*x+H[i][i]*x*x
  if z>limit:break
  rec(k+(x,),z)
rec((),0)
print(stat)
for x in out[:20]:print(x)

assert stat["directions"]==15580 and stat["slice count"]==0 and not out
