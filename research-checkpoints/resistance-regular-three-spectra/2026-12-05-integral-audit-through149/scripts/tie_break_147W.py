"""Max-volume basis tie refinement: choose lexicographically least canonical Gram."""
from certify_frames import *
from itertools import combinations,permutations
from sys import argv
case='147W';r=5
pairs=[(0,j) for j in range(1,r)]+[(i,j) for j in range(2,r) for i in range(1,j)]
perms=list(permutations(range(r)))
def key(A):
 return min(tuple(A[p[i]][p[j]] for i,j in pairs) for p in perms)
def prepare(base):
 G,D,V,W=base
 A=[[(-1)**(i+j)*det([row[:j]+row[j+1:] for k,row in enumerate(G) if k!=i]) for j in range(r)] for i in range(r)]
 u=[tuple(ip(v,z) for z in A) for v in V]
 basekey=key(G)
 def typeok(j):
  if not W[j]:return True
  return not any(abs(u[j][i])==D and key(replace(G,V,[(i,j,0)]))<basekey for i in range(r))
 def pair(i,j):
  p=ip(u[i],V[j]);lb=-2 if W[i] or W[j] else -3
  if p%D or p<D*lb:return False
  if not (W[i] and W[j]):return True
  for a,b in combinations(range(r),2):
   m=abs(u[i][a]*u[j][b]-u[i][b]*u[j][a])
   if m>D*D or (m==D*D and key(replace(G,V,[(a,i,0),(b,j,p//D)]))<basekey):
    return False
  return True
 return typeok,pair

def replace(G,V,reps):
 A=[x[:] for x in G]
 for i,j,dot in reps:
  for k in range(r):A[i][k]=A[k][i]=V[j][k]
  A[i][i]=7
 if len(reps)==2:
  i,j=reps[0][0],reps[1][0]
  A[i][j]=A[j][i]=reps[1][2]
 return A

if __name__=="__main__":
 cert={}
 for i,line in enumerate(open('FAST_147W.in')):
  if i not in (20,26,275):continue
  b=data(case,line);G,D,V,W=b
  tok,ok=prepare(b)
  Q=[j for j in range(r,len(V)) if tok(j) and all(ok(j,k) for k in range(r))]
  state=list(range(r))+Q
  ans=find(constraints(case,b,list(range(r)),state))
  print(json.dumps([i,len(V),len(state),sum(W[j] for j in state),state,ans]),flush=True)
