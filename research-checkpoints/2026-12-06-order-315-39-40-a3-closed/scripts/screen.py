from itertools import combinations
from math import lcm,comb
from fractions import Fraction as F
import json,sys
from pathlib import Path
J=20

def psd(A):
  A=[row[:] for row in A];n=len(A); den=1
  for i in range(n):
    d=A[i][i]
    if d<0:return False
    if not d:
      if any(A[i][k] for k in range(i+1,n)):return False
      continue
    for j in range(i+1,n):
      for k in range(j,n):
        v,r=divmod(d*A[j][k]-A[i][j]*A[i][k],den)
        assert r==0
        A[j][k]=A[k][j]=v
    den=d
  return True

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
def search(f,G,need,distinct=False):
  pairs=list(combinations(range(f),2))
  def adj(i,j):return i!=j and int((min(i,j),max(i,j)) in G)
  budget=[((28-J) if adj(i,j) else (27-J))-sum(adj(i,k)*adj(j,k) for k in range(f)) for i,j in pairs]
  if min(budget)<0:return "codegree"
  A=[[2*J+3 if i==j else (1 if adj(i,j) else -J) for j in range(f)] for i in range(f)]
  if not psd(A):return "non-PSD"
  I=inv(A)
  if I is None:return "non-PSD"
  K,I=I
  den=lcm(*(x.denominator for row in I for x in row));Z=[[int(x*den) for x in row] for row in I]
  rows=[] 
  for mask in range(1<<f):
    if mask.bit_count()<f-3:continue
    S=set(i for i in range(f) if mask>>i&1)
    if any(sum(adj(i,j) for j in S)>28-J for i in range(f) if i not in S):continue
    used=tuple(k for k,(i,j) in enumerate(pairs) if i in S and j in S)
    if any(budget[k]==0 for k in used):continue
    x=[2 if i in S else 1-J for i in range(f)]
    v=[x[k] for k in K];z=[inner(row,v) for row in Z]
    y=[0]*f
    for k,w in zip(K,z):y[k]=w
    if any(inner(a,y)!=u*den for a,u in zip(A,x)):continue
    q0=inner(x,y)
    if q0>(J+5)*den:continue
    q=F(q0,den);y=[F(w,den) for w in y]
    cap=min(need,(J+1)//(q-4)) if q>4 else need
    rows.append((S,x,y,q,int(cap),used))
  N=len(rows)
  if not N or need*min(len(r[-1]) for r in rows)>sum(budget):return None
  rel={}
  for i in range(N):
    for j in range(i,N):
      S,x,y,di,_,_=rows[i]
      T,u,v,dj,_,_=rows[j]
      p=inner(x,v)
      E=any(feasible_pair(di,dj,p,d) for d in ((4,) if distinct else (4,3-J)))
      E=E and not any(sum(adj(a,b) for b in S)==28-J for a in T-S) and not any(sum(adj(a,b) for b in T)==28-J for a in S-T)
      Z=feasible_pair(di,dj,p,3-J) or (not distinct and feasible_pair(di,dj,p,2-2*J))
      rel[i,j]=E,Z
  # derive mandatory edges and nonedges. Simultaneous constraints for common lows.
  def go(ids,budget,start,n):
    if any(sum(t not in rows[k][0] for k in ids)>4 for t in range(f)):return None
    if n==need:
      if any(sum(t in rows[k][0] for k in ids)-2+sum(adj(t,z) for z in rows[j][0])>28-J
             for j in ids for t in range(f) if t not in rows[j][0]):return None
      if not terminal(ids,rows,rel,adj,f,distinct):return None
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
  print("graph",f,sorted(G),flush=True) if f<=5 else None
  ids=go([],budget,0,0)
  return None if ids is None else [sorted(rows[i][0]) for i in ids]




def terminal(ids, rows, rel, adj, f,distinct=False):
  n=len(ids); ss=[rows[j][0] for j in ids]
  P=[[inner(rows[i][1],rows[j][2]) for j in ids] for i in ids]
  di=[25-rows[j][3] for j in ids]
  Z=[{j for j in range(n) if j!=i and rel[min(ids[i],ids[j]),max(ids[i],ids[j])][1]} for i in range(n)]
  forced=[{j for j in range(n) if j!=i and not rel[min(ids[i],ids[j]),max(ids[i],ids[j])][0]} for i in range(n)]
  from math import lcm
  D=lcm(*(F(x).denominator for x in di),*(F(x).denominator for row in P for x in row))
  C=[set() for _ in ids]
  def gram():
    for i,S in enumerate(ss):
      for t in range(f):
        e=t in S
        co=sum(adj(t,u) for u in S)+sum(t in ss[j] for j in range(n) if j!=i and j not in C[i])
        if co>(9 if e else 8):return False
    opts={};G=[[0]*n for _ in ids]
    for i in range(n):G[i][i]=int(di[i]*D)
    for i,j in combinations(range(n),2):
      e=j not in C[i]
      co=len(ss[i]&ss[j])+sum(k not in C[i] and k not in C[j] for k in range(n) if k!=i and k!=j)
      if co>(10 if e else 9):return False
      opts[i,j]=[(-17,False)] if not e else [(4,False)]+([(-17,True)] if co<=9 and not distinct else [])
      opts[i,j]=[(o,s) for o,s in opts[i,j] if (o-P[i][j])**2<=di[i]*di[j]]
      if not opts[i,j]:return False
    for (i,j),Q in list(opts.items()):
      keep=[]
      for o,s in Q:
        p=o-P[i][j]
        if p<0 and p*p==di[i]*di[j]:
          if any(not any(di[i]*(v-P[j][k])==p*(w-P[i][k]) for v,_ in opts[min(j,k),max(j,k)] for w,_ in opts[min(i,k),max(i,k)]) for k in range(n) if k not in (i,j)):
            continue
        keep.append((o,s))
      if not keep:return False
      opts[i,j]=keep
    groups={}
    for i,j in enumerate(ids):groups.setdefault(j,[]).append(i)
    def sumrange(I,K):
      lo=hi=0
      for i in I:
        for j in K:
          if i==j:lo+=di[i];hi+=di[i];continue
          vals=[o-P[i][j] for o,t in opts[min(i,j),max(i,j)]]
          lo+=min(vals);hi+=max(vals)
      return lo,hi
    for I in groups.values():
      _,u=sumrange(I,I)
      if u<0:return False
      for K in groups.values():
        if I[0]>=K[0]:continue
        _,v=sumrange(K,K)
        lo,hi=sumrange(I,K)
        w=min(abs(lo),abs(hi)) if lo*hi>0 else 0
        if w*w>u*v:return False
    used=set()
    def piv(i,j):
      if i==n:return True
      if j==i:
        if not psd([r[:i+1] for r in G[:i+1]]):return False
        return piv(i+1,0)
      for o,s in opts[j,i]:
        if s and (i in used or j in used):continue
        G[i][j]=G[j][i]=int((o-P[i][j])*D)
        if s:used.update((i,j))
        if piv(i,j+1):return True
        if s:used.difference_update((i,j))
      return False
    return piv(1,0)

  def visit(i):
    if i==n:return gram()
    # Groups whose common-low budgets have already saturated.
    dim=len(C[i])
    for j in C[i]:
      if len(C[j])+2 < n-9+len(ss[i]&ss[j]):return False
    
    F={j for j in forced[i] if j>i}
    if any(len(C[j])==2 for j in F):return False
    O={j for j in Z[i]-F if j>i and len(C[j])<2}
    for k in range(3-len(C[i])-len(F)):
      for L in combinations(sorted(O),k):
        E=F|set(L)
        if any(j in E and t not in E and ids[j]==ids[t] and C[j]==C[t] for j in O for t in O if t<j):continue
        U=C[i]|E
        if any(n-len(U)-(len(C[j]) if j<i else 2)+len(ss[i]&ss[j])>9 for j in U):continue
        if any(sum(adj(t,u) for u in S)+sum(t in ss[j] and j not in U for j in range(n) if j!=i)>(9 if t in S else 8) for S in [ss[i]] for t in range(f)):continue
        if any(n-2-len(U)-len(C[j])+len(U&C[j])+len(ss[i]&ss[j])>10 for j in range(i) if j not in U):continue
        if any(n-len(U)-len(C[j])+len(U&C[j])+len(ss[i]&ss[j])>9 for j in U if j<i):continue
        C[i].update(E)
        for j in E:C[j].add(i)
        if visit(i+1):return True
        for j in E:C[j].remove(i)
        C[i].difference_update(E)
    return False
  return visit(0)

def run(paths):
  from collections import Counter
  gg={f:[] for f in range(2,13)}
  for path in paths:
    for line in open(path):
      f,m=map(int,line.split());gg.setdefault(f,[]).append(m)
  out={}
  for f in range(2,13):
    pairs=list(combinations(range(f),2));need=1+(220-17*f+15)//16
    stat=Counter()
    for mask in gg[f]:
      G={e for i,e in enumerate(pairs) if mask>>i&1}
      ans=(search(f,G,need,True) or search(f,G,need+1)) if f in (10,11) else search(f,G,need)
      if ans is None:stat["signature-excluded"]+=1
      elif isinstance(ans,str):stat[ans]+=1
      else:
        stat["open"]+=1
        print("OPEN",f,sorted(G),ans,flush=True)
    out[f]={"minimum_middles":need,"graphs":len(gg[f]),**stat}
    print(f,out[f],flush=True)
  return out

if __name__=='__main__':
  actual=run(sys.argv[1:])
  assert not any(v.get("open") for v in actual.values()), actual
