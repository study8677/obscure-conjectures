from root_data import root_data,matvec,dot
from math import isqrt
from collections import Counter
A,scale,H,R=root_data(7)
basis=[matvec(A,r) for r in R]
sizes=set(range(16,29,2));cut={17*n*scale:n for n in sizes}
lim=max(cut); stats=Counter();survive=[]
def visit(k,z):
 i=len(k)
 if i==7:
  if z not in cut:return
  q=matvec(H,k)
  if any(x%scale for x in q):return
  N=cut[z];stats['directions']+=1
  U={i for i,r in enumerate(R) if dot(k,r)==17}
  if len(U)<N:return
  stats['size test']+=1
  E={i:{j for j in U if dot(R[i],basis[j])==1} for i in U}
  V=U.copy()
  while True:
   W={i for i in V if len(E[i]&V)>=15}
   if W==V:break
   V=W
  if len(V)<N:return
  stats['core test']+=1;survive.append((k,N,len(U),len(V)))
  return
 C=sum(k[j]*H[i][j] for j in range(i))
 for x in range(1+isqrt((lim-z)//H[i][i])):
  w=z+2*C*x+H[i][i]*x*x
  if w>lim:break
  visit(k+(x,),w)
visit((),0)
print(stats)
for row in survive:print(row)

assert stats["directions"]==946 and stats["size test"]==0 and not survive
