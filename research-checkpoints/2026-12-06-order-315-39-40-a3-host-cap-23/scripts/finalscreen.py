from itertools import combinations
from fractions import Fraction as F
import json,sys
from pathlib import Path

def inv(A):
  n=len(A); M=[[F(x) for x in a]+[F(i==j) for j in range(n)] for i,a in enumerate(A)]
  dropped=[]
  for i in range(n):
    # full matrix must be positive definite; singular separately below
    d=M[i][i]
    if d<0 or (d==0 and any(M[i][j] for j in range(i+1,n))):return None
    if d==0:
      dropped.append(i)
      continue
    M[i]=[a/d for a in M[i]]
    for j in range(n):
      if j!=i and M[j][i]:
        c=M[j][i]; M[j]=[a-c*b for a,b in zip(M[j],M[i])]
  K=[i for i in range(n) if i not in dropped]
  if dropped:
    if not K:return K,[]
    _,I=inv([[A[i][j] for j in K] for i in K])
    return K,I
  return K,[a[n:] for a in M]

def inner(x,y):return sum(a*b for a,b in zip(x,y))
def feasible_pair(di,dj,p,d):
  return (d-p)**2<=(J+5-di)*(J+5-dj)
def search(f,G,need):
  pairs=list(combinations(range(f),2))
  def adj(i,j):return i!=j and int((min(i,j),max(i,j)) in G)
  budget=[((28-J) if adj(i,j) else (27-J))-sum(adj(i,k)*adj(j,k) for k in range(f)) for i,j in pairs]
  if min(budget)<0:return "codegree"
  A=[[2*J+3 if i==j else (1 if adj(i,j) else -J) for j in range(f)] for i in range(f)]
  I=inv(A)
  if I is None:return "non-PSD"
  K,I=I
  rows=[] 
  for mask in range(1<<f):
    S=set(i for i in range(f) if mask>>i&1)
    if any(sum(adj(i,j) for j in S)>28-J for i in range(f) if i not in S):continue
    used=tuple(k for k,(i,j) in enumerate(pairs) if i in S and j in S)
    if any(budget[k]==0 for k in used):continue
    x=[2 if i in S else 1-J for i in range(f)]
    z=[inner(row,[x[k] for k in K]) for row in I]
    y=[F(0)]*f
    for k,w in zip(K,z):y[k]=w
    if any(inner(a,y)!=u for a,u in zip(A,x)):continue
    q=inner(x,y)
    if q>J+5:continue
    cap=min(need,(J+1)//(q-4)) if q>4 else need
    rows.append((S,x,y,q,int(cap),used))
  N=len(rows)
  rel={}
  for i in range(N):
    for j in range(i,N):
      S,x,y,di,_,_=rows[i]
      T,u,v,dj,_,_=rows[j]
      p=inner(x,v)
      E=any(feasible_pair(di,dj,p,d) for d in (4,3-J))
      E=E and not any(sum(adj(a,b) for b in S)==28-J for a in T-S) and not any(sum(adj(a,b) for b in T)==28-J for a in S-T)
      Z=feasible_pair(di,dj,p,3-J) or feasible_pair(di,dj,p,2-2*J)
      if J==24 and f==2 and need==9 and S&T:Z=False
      rel[i,j]=E,Z
  # derive mandatory edges and nonedges. Simultaneous constraints for common lows.
  def go(ids,budget,start,n):
    if n==need:
      if any(sum(t in rows[k][0] for k in ids)-2+sum(adj(t,z) for z in rows[j][0])>28-J
             for j in ids for t in range(f) if t not in rows[j][0]):return None
      if J==24 and f==2 and n==9:
        if not special_24(ids,rows,rel,adj):return None
      return ids
    for i in range(start,N):
      S,_,_,q,cap,used=rows[i]
      if ids.count(i)>=cap or any(budget[k]==0 for k in used):continue
      if any(not any(rel[j,i]) for j in ids):continue
      seq=ids+[i]
      if any(sum(not rel[min(j,k),max(j,k)][0] for b,k in enumerate(seq) if a!=b)>2 for a,j in enumerate(seq)):continue
      if any(sum(not rel[min(j,k),max(j,k)][1] and t in rows[k][0] for b,k in enumerate(seq) if a!=b)+sum(adj(t,z) for z in rows[j][0])>28-J for a,j in enumerate(seq) for t in range(f) if t not in rows[j][0]):continue
      if any(not rel[j,k][0] and sum(not rel[min(j,l),max(j,l)][1] and not rel[min(k,l),max(k,l)][1] for c,l in enumerate(seq) if c!=a and c!=b)+len(rows[j][0]&rows[k][0])>29-J for a,j in enumerate(seq) for b,k in enumerate(seq) if a<b):continue
      B=list(budget)
      for k in used:B[k]-=1
      out=go(seq,B,i,n+1)
      if out:return out
    return None
  ids=go([],budget,0,0)
  return None if ids is None else [sorted(rows[i][0]) for i in ids]




def special_24(ids,rows,rel,adj):
  ss=[rows[j][0] for j in ids]
  # A permissible nonedge has no shared full and must have exactly 2 missing neighbors per endpoint.
  F=[{j for j in range(9) if j!=i and rel[min(ids[i],ids[j]),max(ids[i],ids[j])][1]} for i in range(9)]
  forced=[{j for j in range(9) if j!=i and not rel[min(ids[i],ids[j]),max(ids[i],ids[j])][0]} for i in range(9)]
  A=[[False]*9 for _ in range(9)]
  def verify_graph():
    B=[{j for j in range(9) if A[i][j]}for i in range(9)]
    for i,s in enumerate(ss):
      for t in range(2):
        if t not in s and sum(adj(t,z) for z in s)+sum(t in ss[j] and j not in B[i] for j in range(9) if j!=i)>4:return False
    if any(B[i]&B[j] for i in range(9) for j in B[i]):return False
    # Full exact Gram, with every middle omission distinct on a nonedge, and
    # using the generous possible edge dot choices 4 or -21 if omissions coincide.
    # For bisection with 3+3+3, the triangle-free degree rule suffices paired with the
    # simple PSD upper bound sum test on the first two three-member groups.
    G=[{j for j in range(9) if ss[j]=={i}} for i in range(2)]
    if all(len(g)==3 for g in G) and sum(j in B[i] for i in G[0] for j in G[1])==6:return False
    return True
  def go(i):
    if i==9:return verify_graph()
    deg=sum(A[i]);p0={j for j in F[i] if j>i}
    must={j for j in forced[i] if j>i}
    for goal in (0,2):
      if not len(must)<=goal-deg<=len(p0):continue
      for ss1 in combinations(sorted(p0-must),goal-deg-len(must)):
       E=must|set(ss1)
       if any(sum(A[j])>=2 for j in E):continue
       for j in E:A[i][j]=A[j][i]=True
       if go(i+1):return True
       for j in E:A[i][j]=A[j][i]=False
    return False
  return go(0)

if __name__=='__main__':
  import json,sys
  from collections import Counter
  J=int(sys.argv[2]); goal=11 if J==24 else 9
  gg={f:[] for f in range(1,9)}
  for line in open(sys.argv[1]):
    f,mask=map(int,line.split());gg[f].append(mask)
  gg[8]=[mask|(e<<21) for mask in gg[7] for e in range(128)]
  screens={}
  for f in range(max(2,goal-(33-J)),33-J):
    pairs=list(combinations(range(f),2)) if f<8 else list(combinations(range(7),2))+[(i,7) for i in range(7)]
    need=goal-f
    stats=Counter()
    for mask in gg[f]:
      G={e for i,e in enumerate(pairs) if mask>>i&1}
      out=search(f,G,need)
      if out is None:stats['signature-excluded']+=1
      elif isinstance(out,str):stats[out]+=1
      else:
        if stats['open']<8:print('OPEN',J,f,sorted(G),out,flush=True)
        stats['open']+=1
    assert sum(stats.values())=={2:2,3:4,4:11,5:34,6:156,7:1044,8:133632}[f]
    assert not stats['open'], (J,f,dict(stats))
    screens[str(f)]={'minimum_middles':need,**dict(stats)}
    print(J,f,screens[str(f)],flush=True)
  print(json.dumps(screens,sort_keys=True,indent=2))
