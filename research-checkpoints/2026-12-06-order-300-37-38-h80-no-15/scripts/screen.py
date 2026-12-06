from itertools import combinations
from fractions import Fraction as F
import json,sys
from pathlib import Path

def inv(A):
  n=len(A); M=[[F(x) for x in a]+[F(i==j) for j in range(n)] for i,a in enumerate(A)]
  for i in range(n):
    # full matrix must be positive definite; singular separately below
    d=M[i][i]
    if d<0 or (d==0 and any(M[i][j] for j in range(i+1,n))):return None
    if d==0:raise RuntimeError("Unexpected singular PSD full Gram; not certified")
    M[i]=[a/d for a in M[i]]
    for j in range(n):
      if j!=i and M[j][i]:
        c=M[j][i]; M[j]=[a-c*b for a,b in zip(M[j],M[i])]
  return [a[n:] for a in M]

def inner(x,y):return sum(a*b for a,b in zip(x,y))
def feasible_pair(di,dj,p,d):
  return (d-p)**2<=(20-di)*(20-dj)
def search(f,G,need):
  pairs=list(combinations(range(f),2))
  def adj(i,j):return i!=j and int((min(i,j),max(i,j)) in G)
  budget=[(5 if adj(i,j) else 1)-sum(adj(i,k)*adj(j,k) for k in range(f)) for i,j in pairs]
  if min(budget)<0:return "codegree"
  A=[[33 if i==j else (1 if adj(i,j) else -15) for j in range(f)] for i in range(f)]
  I=inv(A)
  if I is None:return "non-PSD"
  rows=[] 
  for mask in range(1<<f):
    S=set(i for i in range(f) if mask>>i&1)
    if any(sum(adj(i,j) for j in S)>2 for i in range(f) if i not in S):continue
    used=tuple(k for k,(i,j) in enumerate(pairs) if i in S and j in S)
    if any(budget[k]==0 for k in used):continue
    x=[2 if i in S else -14 for i in range(f)]
    y=[inner(row,x) for row in I]
    q=inner(x,y)
    if q>20:continue
    cap=min(need,16//(q-4)) if q>4 else need
    rows.append((S,x,y,q,int(cap),used))
  N=len(rows)
  rel={}
  for i in range(N):
    for j in range(i,N):
      S,x,y,di,_,_=rows[i]
      T,u,v,dj,_,_=rows[j]
      p=inner(x,v)
      E=any(feasible_pair(di,dj,p,d) for d in (4,-12))
      E=E and not any(sum(adj(a,b) for b in S)==2 for a in T-S) and not any(sum(adj(a,b) for b in T)==2 for a in S-T)
      Z=feasible_pair(di,dj,p,-12) or feasible_pair(di,dj,p,-28)
      rel[i,j]=E,Z
  # derive mandatory edges and nonedges. Simultaneous constraints for common lows.
  def go(ids,budget,start,n):
    if n==need:return ids
    for i in range(start,N):
      S,_,_,q,cap,used=rows[i]
      if ids.count(i)>=cap or any(budget[k]==0 for k in used):continue
      if any(not any(rel[j,i]) for j in ids):continue
      seq=ids+[i]
      if any(sum(not rel[min(j,k),max(j,k)][0] for b,k in enumerate(seq) if a!=b)>5 for a,j in enumerate(seq)):continue
      if any(sum(not rel[min(j,k),max(j,k)][1] and t in rows[k][0] for b,k in enumerate(seq) if a!=b)+sum(adj(t,z) for z in rows[j][0])>2 for a,j in enumerate(seq) for t in range(f) if t not in rows[j][0]):continue
      if any(not rel[j,k][0] and sum(not rel[min(j,l),max(j,l)][1] and not rel[min(k,l),max(k,l)][1] for c,l in enumerate(seq) if c!=a and c!=b)+len(rows[j][0]&rows[k][0])>3 for a,j in enumerate(seq) for b,k in enumerate(seq) if a<b):continue
      B=list(budget)
      for k in used:B[k]-=1
      out=go(seq,B,i,n+1)
      if out:return out
    return None
  ids=go([],budget,0,0)
  return None if ids is None else [sorted(rows[i][0]) for i in ids]

if __name__=='__main__':
  assert [r for r in range(16) if r-F(r*r,16)<=3]==[0,1,2,3,4,12,13,14,15]
  assert [16*(3-r)+r*r for r in (13,14,15)]==[9,20,33]
  assert 576-14*3-3*24-14*24==126
  assert 3*9-6*7<0 and 2*9-2*7==4
  for norm,options,sums in [(20,(6,-10),{-4}),(33,(3,-13),{-10,6}),(33,(13,-3),{-6,10}),(20,(10,-6),{4}),(9,(7,-9),{-2})]:
    assert {a+b for a in options for b in options if (a+b)**2<=4*norm}==sums
  assert F(16,4)+F(256,32)==12 and F(100,4)+F(256,32)==33
  assert F(130,9)-2>0 and (F(130,9)-2)**2>(20-F(100,9))*(33-F(169,9))
  assert 2*F(169,9)-33>1 and F(100,9)>4+F(16,3)
  assert 6*11+5*10+9==125 and 7*9+4*10+11<126
  assert F(40,9)>1+F(13,4) and F(24,7)>1+F(9,4)
  assert not [d for d in range(0,36,2) if d>=F(240,7)]
  assert F(20,7)>2+F(11,16) and 117+140*9+165*3<15*126
  graphs=[tuple(map(int,line.split())) for line in open(sys.argv[1])]
  cert=Path(sys.argv[2])
  screens={}
  for f in range(4,8):
    keep=[]
    stats={"codegree":0,"non-PSD":0,"signature-excluded":0}
    need=next(m for m in range(10) if 140*m+165*f+117>=1890)
    for nf,mask in graphs:
      if nf!=f:continue
      G={e for b,e in enumerate(combinations(range(f),2)) if mask>>b&1}
      out=search(f,G,need)
      if out is None: stats["signature-excluded"]+=1
      elif isinstance(out,str): stats[out]+=1
      else: keep.append((sorted(G),out))
    assert not keep,keep
    assert sum(stats.values())=={4:11,5:34,6:156,7:1044}[f]
    screens[str(f)]={"minimum_middles":need,**stats}
  R=json.loads((cert/"roster-input.json").read_text())
  S=[r for r in R["ordinary_modes"] if r[1]!=15]
  T={k:[row for row in rows if not any(c[0]=="O" and 15 in c[1] for c in row)] for k,rows in R["rows"].items()}
  T={k:len(v) for k,v in T.items() if v}
  out={"screens":screens,"ordinary_modes":S,"abstract_counts":T}
  print(json.dumps(out,sort_keys=True,indent=2))
  if len(sys.argv)>3:assert out==json.loads((cert/"certificate.json").read_text())
