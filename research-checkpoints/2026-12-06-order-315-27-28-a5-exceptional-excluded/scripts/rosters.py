from e7_modes import model,dot,N,o
from fractions import Fraction as F
from itertools import combinations
from sys import argv
from collections import Counter
def walk(k,C):
 A,B,V,M=model(k,C);n=len(V)
 cap=B[2:2+(28-k)]
 h=[sum(z)-1 for z in M]
 t=sum(dot(N[i],N[j])==4 for i,j in combinations([i for i in range(32)if C>>i&1],2))
 target=(472-k)//2-t
 q=[12-dot(v,v) for v in V]
 E=[[((4-dot(x,y))**2<=q[i]*q[j]) and sum(a*b for a,b in zip(M[i],M[j]))<=12 for j,y in enumerate(V)]for i,x in enumerate(V)]
 Z=[[(dot(x,y)**2<=q[i]*q[j]) and sum(a*b for a,b in zip(M[i],M[j]))<=9 for j,y in enumerate(V)]for i,x in enumerate(V)]
 U=[B[2+len(cap)+i] for i in range(n)]
 # Every vertex belongs to at least one category according to its projection.
 order=sorted(range(n),key=lambda i:(-h[i],i))
 stat=Counter()
 hits=[[sum(a*b for a,b in zip(m,z)) for z in M] for m in M]
 near={}
 for i,x in enumerate(V):
  for j,y in enumerate(V):
   p=dot(x,y);t0=dot(y,y)
   for r in range(1,U[j]+1):
    if i==j:continue
    sums=[s for s in range(r+1) if (4*s-r*p)**2<=q[i]*(r*q[j]+r*(r-1)*(4-t0)) and (s==0 or E[i][j]) and (s==r or Z[i][j])]
    near[i,j,r]=(sums[0],sums[-1]) if sums else None
 def finish(ids,S):
  required=2*(target-S);groups=Counter(ids);per={}
  for i in groups:
   for j,r in groups.items():
    if i==j:continue
    v=near[i,j,r]
    if v is None:return False
    per[i,j]=v
  for j,r in groups.items():
   if r<2:continue
   forced=r*q[j]+r*(r-1)*(4-dot(V[j],V[j]))<8
   if forced and not E[j][j]:return False
   lim=r*(r-1)//2*(12-(h[j]+1)-(r-2 if forced else 0))
   co=0
   for i,s in groups.items():
    if i==j:continue
    z=per[i,j][0];co+=s*z*(z-1)//2
   if co>lim:return False
  di={i:min(15-h[i],r-1+sum(per[i,j][1] for j in groups if i!=j))for i,r in groups.items()}
  D=sum(di[i]*r for i,r in groups.items())-required
  if D<0:return False
  dleft=dict.fromkeys(groups,0)
  for i,r in groups.items():
   for j,s in groups.items():
    if i>j or (i==j and r==1):continue
    en=E[i][j] and di[i]+di[j]-D<=k+12-hits[i][j]
    no=Z[i][j] and di[i]+di[j]-D<=k+7-hits[i][j]
    if not en and not no:return False
    if en:
     dleft[i]+=s-int(i==j)
     if i!=j:dleft[j]+=r
  return sum(r*min(di[i],dleft[i])for i,r in groups.items())>=required
 def go(s,left,Bq,ids,S):
  if left==0:
    if S>=-B[1]:
      stat['coarse']+=1
      if finish(ids,S):
        stat['left']+=1
        if stat['left']<=3: print('OPEN-X',k,C,ids,S,flush=True)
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
