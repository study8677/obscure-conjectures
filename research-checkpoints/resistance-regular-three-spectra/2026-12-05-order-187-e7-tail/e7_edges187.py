"""Exact edge-count extension of the residual projection test."""
from e7_residual_tri187 import *
from itertools import combinations_with_replacement
def edgesystem(m,mask):
 E,U,N=system(m,mask);P=system(m,mask,True)
 C,A=conditions(m,mask,P)
 off=[{*next(r.keys() for r,b in C[i][-1:])} for i in range(N)]
 pairs=[(i,j) for i,j in combinations_with_replacement(range(N),2) if j in off[i]]
 Q=len(pairs)
 H=[int(x) for x in open('E7_GRAPH.in').read().splitlines()[:27]]
 J=[i for i in range(27) if mask>>i&1]
 inc=[[] for _ in P]
 cap=[]
 for i,(d,f,j,q,k) in enumerate(P):
  cap.append(3 if f==3 and j==1 else (2 if j==D else 1) if f==4 else 21)
 for v,(i,j) in enumerate(pairs,N):
  inc[i].append((v,j,2 if i==j else 1))
  if i!=j:inc[j].append((v,i,1))
  # Simple graph edges are bounded by each endpoint population times a cap.
  U.append(({v:1,i:-(cap[j] if i!=j else (cap[j]-1)//2)},0)) if i==j and cap[i]%2==1 else None
  if i!=j:
   U.append(({v:1,i:-cap[j]},0))
   U.append(({v:1,j:-cap[i]},0))
 for i,(d,f,j,q,k) in enumerate(P):
  h=sum(d)
  low=14-h-k
  E.append(({i:-low,**{e:mult for e,j,mult in inc[i]}},0))
  inner=sum(d[b] and d[c] and (H[J[b]]>>J[c]&1) for b in range(len(J)) for c in range(b))
  budget=38-low//2-inner-k*(k-1)//2-low*(low-1)//2
  if budget>0:
   z={i:budget}
   for e,j,mult in inc[i]:
    dots=P[j][0];kk=P[j][4]
    z[e]=-mult*(sum(x*y for x,y in zip(d,dots))+min(k,kk))
   U.append((z,0))
 for h,v in enumerate(J):
  NG=[i for i,u in enumerate(J) if H[v]>>u&1]
  t=sum(bool(H[J[i]]>>J[j]&1) for i,j in combinations(NG,2))
  need=15-len(NG)
  row={i:x[0][h]*sum(x[0][j] for j in NG) for i,x in enumerate(P) if x[0][h]}
  for e,(i,j) in enumerate(pairs,N):
   if P[i][0][h] and P[j][0][h]:row[e]=1
  E.append((row,(123-need)//2-t))
 return E,U,N+Q
def run(mode,path):
 rec=iter(map(json.loads,open(path))) if mode=='verify' else None
 for m,a,_,v in map(json.loads,open('E7_RESIDUAL_TRI_CERTS.jsonl')):
  if v is not None:continue
  S=edgesystem(m,a)
  if rec is None:
   c=find(S);print(json.dumps([m,a,S[2],c],separators=(',',':')),flush=True)
  else:
   mm,aa,n,c=next(rec);assert (mm,aa,n)==(m,a,S[2])
   if c is not None:assert verify(S,c)
 if rec is not None:assert next(rec,None) is None
if __name__=='__main__':run(*sys.argv[1:])
