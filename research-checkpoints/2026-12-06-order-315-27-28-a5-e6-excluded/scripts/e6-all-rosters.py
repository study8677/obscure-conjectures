from e6_modes import model,dot,N,o
from fractions import Fraction as F
from itertools import combinations
from sys import argv
from collections import Counter
def walk(k,C):
 A,B,V,M=model(k,C);n=len(V)
 cap=B[2:2+(28-k)]
 h=[sum(z)-1 for z in M]
 t=sum(dot(N[i],N[j])==36 for i,j in combinations([i for i in range(20)if C>>i&1],2))
 target=(472-k)//2-t
 q=[108-dot(v,v) for v in V]
 E=[[((36-dot(x,y))**2<=q[i]*q[j]) and sum(a*b for a,b in zip(M[i],M[j]))<=12 for j,y in enumerate(V)]for i,x in enumerate(V)]
 Z=[[(dot(x,y)**2<=q[i]*q[j]) and sum(a*b for a,b in zip(M[i],M[j]))<=9 for j,y in enumerate(V)]for i,x in enumerate(V)]
 U=[B[2+len(cap)+i] for i in range(n)]
 # Every vertex belongs to at least one category according to its projection.
 order=sorted(range(n),key=lambda i:(-h[i],i))
 stat=Counter()
 def finish(ids,S):
  S0=S;need=target-S;N=len(ids)
  good=[[E[u][v] and i!=j for j,v in enumerate(ids)] for i,u in enumerate(ids)]
  groups=Counter(ids)
  per={};mn={}
  for u in groups:
   for v,r in groups.items():
    if u==v:
     per[u,v]=r-1;continue
    p=dot(V[u],V[v]);sums=[s for s in range(r+1) if ((36*s-r*p)**2<=q[u]*(r*q[v]+r*(r-1)*(36-dot(V[v],V[v])))) and (s==0 or E[u][v]) and (s==r or Z[u][v])]
    if not sums:return False
    per[u,v]=max(sums);mn[u,v]=min(sums)
  for v,r in groups.items():
   if r<2:continue
   forced=(r*q[v]+r*(r-1)*(36-dot(V[v],V[v]))<72)
   if forced and not E[v][v]:return False
   lim=r*(r-1)//2*(12-(h[v]+1)-(r-2 if forced else 0))
   contrib=0
   for u,n in groups.items():
    if u==v:continue
    j=mn[u,v];contrib+=n*j*(j-1)//2
   if contrib>lim:return False
  di=[min(15-h[u],sum(per[u,v] for v in groups)) for u in ids]
  if sum(di)<2*need:return False
  D=sum(di)-2*need
  for i,j in combinations(range(N),2):
   u,v=ids[i],ids[j];hi=sum(a*b for a,b in zip(M[u],M[v]))
   good[i][j]=good[j][i]=good[i][j] and di[i]+di[j]-D<=k+12-hi
   z=Z[u][v] and di[i]+di[j]-D<=k+7-hi
   if not z and not good[i][j]:return False
  return sum(min(di[i],sum(g)) for i,g in enumerate(good))>=2*need
 def go(s,left,Bq,ids,S):
  if left==0:
    if S>=-B[1]:
      stat['coarse']+=1
      if finish(ids,S):
        stat['left']+=1
        print('ROSTER',k,C,S,*ids,flush=True)
    return
  if s==n or S+min(sum(Bq),left*h[order[s]])<-B[1]:return
  i=order[s]; H=[j for j in range(len(cap)) if M[i][j+1]]
  if any(not(E[i][j] or Z[i][j]) for j in ids):
    go(s+1,left,Bq,ids,S);return
  stop=min([U[i],left]+[Bq[j] for j in H])
  if not(E[i][i] or Z[i][i]):stop=min(stop,1)
  # Prune a bound on each remaining vertex by its projection occupancy and slots.
  rest=list(Bq)
  for m in range(stop+1):
    go(s+1,left-m,rest,ids+[i]*m,S+m*h[i])
    for j in H:rest[j]-=1
 go(0,k,cap,[],0)
 print(k,C,dict(stat),flush=True)
if __name__=='__main__':
 for line in open(argv[1]):
  if line.startswith('OPEN '):
   _,k,C=line.split(); walk(int(k),int(C))
