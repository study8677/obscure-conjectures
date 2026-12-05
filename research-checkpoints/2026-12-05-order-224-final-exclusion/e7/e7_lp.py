from fractions import Fraction as F
from math import comb,lcm
from itertools import combinations
import json,sys
from small_orbits import dot,model

def system(mask):
 sc,H,K,V,W,z,A=model()
 idx=[i for i in range(len(V)) if mask>>i&1]
 target=[28*z[j]-sum(dot(V[i],K[j]) for i in idx) for j in range(7)]
 rc=[];maps=[];projs=[]
 for w in W:
  v=[dot(V[i],w) for i in idx]
  if min(v)<0 or max(v)>1 or not sum(v) or sum(v)>25:continue
  bit=sum(1<<i for i,b in zip(idx,v) if b)
  c=[(A[i]&bit).bit_count() if b else 0 for i,b in zip(idx,v)]
  if max(c)>14:continue
  f=[F(dot(w,k),sc) for k in H];norm=dot(w,f)
  assert 1<norm<=3
  projs.append((tuple(w),f,norm))
  rc.append((v,c));maps.append(bit)
 M={}
 for i,(p,a,u) in enumerate(projs):
  for j,(q,b,v) in enumerate(projs[:i+1]):
   ip=dot(p,b); h=(maps[i]&maps[j]).bit_count()
   M[i,j]=M[j,i]=any(h<=10+2*e and (e-ip)**2<=(3-u)*(3-v) for e in (0,1))
 caps=[min(int(F(2)/(u-1)),164 if M[i,i] else 1) for i,(p,a,u) in enumerate(projs)]
 C=[[] for _ in projs];rhs=[];slack=[]
 def row(a,b,le=False):
  if le:slack.append(len(rhs))
  rhs.append(b)
  for u,v in zip(C,a):u.append(v)
 for j in range(7):row([p[j] for p,u,v in projs],target[j])
 row([1]*len(C),164,True)
 for j,i in enumerate(idx):
  h=(mask&A[i]).bit_count();k=26-h
  row([v[j] for v,c in rc],k)
  nh=mask&A[i]
  e=sum((A[t]&nh).bit_count() for t in idx if nh>>t&1)//2
  mixed=211-k//2-e
  need=max(2*mixed-14*k,mixed-comb(k,2))
  row([-c[j] for v,c in rc],-need,True)
  row([ c[j] for v,c in rc],mixed,True)
 for i,b in enumerate(caps):row([int(i==j) for j in range(len(C))],b,True)
 SS=[tuple(int(i==j) for j in range(len(rhs))) for i in slack]
 return C,rhs,SS,M
def verify(mask,tree):
 C,b,S,M=system(mask);seen={}
 def check(i,K):
  assert 0<=i<len(tree)
  if i in seen:assert seen[i]==K;return
  seen[i]=K;nd=tree[i]
  if nd[0]=='c':
   y=nd[1];assert len(y)==len(b) and all(type(z) is int for z in y)
   assert dot(y,b)<0 and all(dot(y,x)>=0 for x in S+[C[j] for j in K])
  else:
   assert nd[0]=='s';p,q,x,y=nd[1:]
   assert p!=q and p in K and q in K and not M[p,q]
   assert 0<=x<i and 0<=y<i
   check(x,K-{p});check(y,K-{q})
 check(len(tree)-1,frozenset(range(len(C))));assert len(seen)==len(tree)
def solve(mask):
 import numpy as np
 from scipy.optimize import linprog
 C,b,S,M=system(mask);memo={};nodes=[]
 def go(K):
  if K in memo:return memo[K]
  if len(memo)>2000:raise RuntimeError('LIMIT')
  I=sorted(K);A=[C[i] for i in I]+S
  r=linprog(np.zeros(len(A)),A_eq=np.array(A).T,b_eq=b,bounds=(0,None),method='highs')
  if r.status==2:
   z=linprog(np.array(b,float),A_ub=-np.array(A,float),b_ub=np.zeros(len(A)),bounds=[(-1,1)]*len(b),method='highs')
   h=[0]*len(b);h[7]=1+max(sum(abs(y) for y in a) for a in A)
   for s in S:h[s.index(1)]=max(1,h[s.index(1)])
   t=-z.fun/(4*(abs(dot(h,b))+1))
   p=[u+t*v for u,v in zip(z.x,h)]
   for scale in (10**3,10**5,10**7,10**9,10**11,10**13):
    y=[round(scale*u) for u in p]
    if dot(y,b)<0 and all(dot(y,a)>=0 for a in A):break
   else:raise RuntimeError('NO-CERT')
   nd=['c',y]
  elif r.success:
   P={i:v for i,v in zip(I,r.x) if v>1e-8}
   hit=max(((P[i]*P[j],i,j) for i,j in combinations(P,2) if not M[i,j]),default=None)
   if hit is None:raise RuntimeError('OPEN')
   _,i,j=hit;nd=['s',i,j,go(K-{i}),go(K-{j})]
  else:raise RuntimeError('SOLVER')
  v=len(nodes);nodes.append(nd);memo[K]=v;return v
 try:go(frozenset(range(len(C))))
 except RuntimeError as e:return str(e),None
 verify(mask,nodes);return 'EXCLUDED',nodes
if __name__=='__main__':
 masks=[int(line.split()[1]) for line in open('orbits.out')]
 known={} if len(sys.argv)==1 else {i:x for i,x in json.load(open(sys.argv[1]))}
 res=[]
 for m in masks:
  if len(sys.argv)==1:s,t=solve(m)
  elif m in known:t=known.pop(m);verify(m,t);s='EXCLUDED'
  else:s,t='not excluded',None
  if t is not None:res.append((m,t))
  print(m,s,len(t or []))
 if len(sys.argv)==1:
  with open('orbits-witnesses.json','w') as f:json.dump(res,f,separators=(',',':'));f.write(chr(10))
 else:assert not known
