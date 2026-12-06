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
  return (d-p)**2<=(19-di)*(19-dj)
def search(f,G,need):
  pairs=list(combinations(range(f),2))
  def adj(i,j):return i!=j and int((min(i,j),max(i,j)) in G)
  budget=[(6 if adj(i,j) else 2)-sum(adj(i,k)*adj(j,k) for k in range(f)) for i,j in pairs]
  if min(budget)<0:return "codegree"
  A=[[31 if i==j else (1 if adj(i,j) else -14) for j in range(f)] for i in range(f)]
  I=inv(A)
  if I is None:return "non-PSD"
  K,I=I
  rows=[] 
  for mask in range(1<<f):
    S=set(i for i in range(f) if mask>>i&1)
    if any(sum(adj(i,j) for j in S)>3 for i in range(f) if i not in S):continue
    used=tuple(k for k,(i,j) in enumerate(pairs) if i in S and j in S)
    if any(budget[k]==0 for k in used):continue
    x=[2 if i in S else -13 for i in range(f)]
    z=[inner(row,[x[k] for k in K]) for row in I]
    y=[F(0)]*f
    for k,w in zip(K,z):y[k]=w
    if any(inner(a,y)!=u for a,u in zip(A,x)):continue
    q=inner(x,y)
    if q>19:continue
    cap=min(need,15//(q-4)) if q>4 else need
    rows.append((S,x,y,q,int(cap),used))
  N=len(rows)
  rel={}
  for i in range(N):
    for j in range(i,N):
      S,x,y,di,_,_=rows[i]
      T,u,v,dj,_,_=rows[j]
      p=inner(x,v)
      E=any(feasible_pair(di,dj,p,d) for d in (4,-11))
      E=E and not any(sum(adj(a,b) for b in S)==3 for a in T-S) and not any(sum(adj(a,b) for b in T)==3 for a in S-T)
      Z=feasible_pair(di,dj,p,-11) or feasible_pair(di,dj,p,-26)
      rel[i,j]=E,Z
  # derive mandatory edges and nonedges. Simultaneous constraints for common lows.
  def go(ids,budget,start,n):
    if n==need:
      if n==13 and all(rows[j][0]&rows[k][0] for a,j in enumerate(ids) for k in ids[a+1:]):return None
      return ids
    for i in range(start,N):
      S,_,_,q,cap,used=rows[i]
      if ids.count(i)>=cap or any(budget[k]==0 for k in used):continue
      if any(not any(rel[j,i]) for j in ids):continue
      seq=ids+[i]
      if any(sum(not rel[min(j,k),max(j,k)][0] for b,k in enumerate(seq) if a!=b)>6 for a,j in enumerate(seq)):continue
      if any(sum(not rel[min(j,k),max(j,k)][1] and t in rows[k][0] for b,k in enumerate(seq) if a!=b)+sum(adj(t,z) for z in rows[j][0])>3 for a,j in enumerate(seq) for t in range(f) if t not in rows[j][0]):continue
      if any(not rel[j,k][0] and sum(not rel[min(j,l),max(j,l)][1] and not rel[min(k,l),max(k,l)][1] for c,l in enumerate(seq) if c!=a and c!=b)+len(rows[j][0]&rows[k][0])>4 for a,j in enumerate(seq) for b,k in enumerate(seq) if a<b):continue
      B=list(budget)
      for k in used:B[k]-=1
      out=go(seq,B,i,n+1)
      if out:return out
    return None
  ids=go([],budget,0,0)
  return None if ids is None else [sorted(rows[i][0]) for i in ids]


if __name__=='__main__':
  from collections import Counter
  assert [r for r in range(15) if r-F(r*r,15)<=3]==[0,1,2,3,4,11,12,13,14]
  assert [15*(3-r)+r*r for r in (4,11,12,13,14)]==[1,1,9,19,31]
  for r in (4,12):
    assert r*r==16*(15*(3-r)+r*r)
    assert {(hit, d) for hit in (0,1) for d in (1,16) if (15*hit-r+F(r*d,16)) in (0,15)}=={(0,16),(1,16)}
  assert 11**2>16
  assert 576-13*2-2*24-15-14*24==151
  assert 130*13+154*2<14*151
  assert 130*12+154*3<14*151
  assert F(24,5)>1+F(13*4,15)
  assert F(20,7)>2+F(12,15)
  gg={f:[] for f in range(3,9)}
  for line in open(sys.argv[1]):
    f,mask=map(int,line.split())
    if f in gg:gg[f].append(mask)
  gg[8]=[mask|(extra<<21) for mask in gg[7] for extra in range(128)]
  assert [len(gg[f]) for f in range(3,9)]==[4,11,34,156,1044,133632]
  screen={}
  for f in range(3,9):
    pairs=list(combinations(range(f),2)) if f!=8 else list(combinations(range(7),2))+[(i,7) for i in range(7)]
    need=next(m for m in range(14) if 130*m+154*f>=14*151)
    stats=Counter()
    for mask in gg[f]:
      G={e for i,e in enumerate(pairs) if mask>>i&1}
      out=search(f,G,need)
      if out is None:stats['signature-excluded']+=1
      elif isinstance(out,str):stats[out]+=1
      else:raise AssertionError((f,need,sorted(G),out))
    screen[str(f)]={'minimum_middles':need,**dict(stats)}
  cert=Path(sys.argv[2])
  R=json.loads((cert/'roster-input.json').read_text())
  S=[r for r in R['ordinary_modes'] if r[1]!=14]
  T={k:[row for row in rows if not any(c[0]=='O' and 14 in c[1] for c in row)] for k,rows in R['rows'].items()}
  T={k:len(v) for k,v in T.items() if v}
  out={'screens':screen,'ordinary_modes':S,'abstract_counts':T}
  print(json.dumps(out,sort_keys=True,indent=2))
  if len(sys.argv)>3:assert out==json.loads((cert/'certificate.json').read_text())
