"""Exact replay of nonnegative-moment exclusion certificates for order 220."""
import gzip, json, lzma, sys
from itertools import combinations, combinations_with_replacement
from time import monotonic
from fractions import Fraction as F
from functools import lru_cache
CASES={'24-25':(3,224,24,25,2,20,28,86),'32-33':(3,224,32,33,2,28,36,38),'37-38':(4,224,37,38,8,28,40,180),'39-40':(4,224,39,40,6,32,42,176),'225-27-28':(3,225,27,28,6,20,30,43),'225-51-52':(3,225,51,52,5,45,54,177),'225-27-root5':(4,225,27,28,5,21,30,41),'225-27-root6':(4,225,27,28,6,20,30,99),'225-36-37':(4,225,36,37,5,30,39,104),'220reg':(4,220,30,31,5,24,33,56)}
CASES["240-37-38"]=(4,240,37,38,6,30,40,104)
CASES["243-33-34"]=(4,243,33,34,5,27,36,11)
CASES.update({'245-38-40-2-95':(4,245,38,40,2,35,42,95),'245-39-40-10-201':(4,245,39,40,10,28,42,201)})
CASES["252-45-46-2-152"]=(4,252,45,46,2,42,48,152)
CASES["256-41-42-8-160"]=(4,256,41,42,8,32,44,160)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def det(g):
 if not g:return 1
 return sum((-1)**i*e*det([r[:i]+r[i+1:] for r in g[1:]]) for i,e in enumerate(g[0]))
def exact(x,y):
 assert x%y==0
 return x//y
@lru_cache(maxsize=None)
def value_mode(n,a,b,c,sc,off,p,x,y):
 if (p+off)%sc:return 0
 m=0
 for e in (0,1):
  w=(p+off)//sc+(x+y-b-c)*e
  if not 0<=w<=min(x,y)-e:continue
  for i1,i2 in ((b,c),(a,c),(a,b)):
   X=n*(w-(x+y-i1-i2)*e)-i1*i2
   dg=lambda q:n*(q*q+q-(i1+i2)*q+i1*i2)-i1*i2
   if X*X>dg(x)*dg(y):break
  else:m|=1<<e
 return m

class Problem:
 def __init__(self,seq):
  r,n,d,h,a,b,c,H=CASES[sys.argv[1]]
  self.d=d;self.h=h;self.r=r;self.a=a
  z=F(b*c,n);sc=z.denominator;off=z.numerator;off0=(-off)%sc;S=sc*(b-a)*(c-a)
  self.mark_shift=exact(a*off0,sc)
  pairs=list(combinations_with_replacement(range(r),2))
  m0=r*r;G=[seq[i:i+r] for i in range(0,m0,r)];D,k,L,R=seq[m0:m0+4]
  assert len(seq)==m0+4+r*(L+R) and D==det(G)>0
  v=[tuple(seq[i:i+r]) for i in range(m0+4,len(seq),r)]+list(map(tuple,G))
  t=[0]*L+[1]*R+[0]*k+[1]*(r-k);deg=[(d,h)[i] for i in t]
  Q=[[(-1)**(i+j)*det([[G[u][v] for v in range(r) if v!=i] for u in range(r) if u!=j]) for j in range(r)] for i in range(r)]
  W=[tuple(dot(row,x) for row in Q) for x in v]
  B=list(range(len(v)-r,len(v)))
  start=B[0]
  @lru_cache(maxsize=None)
  def pm(i,j):
   if j>=start:p=v[i][j-start]
   elif i>=start:p=v[j][i-start]
   else:
    p=dot(v[i],W[j])
    if p%D:return 0
    p//=D
   return value_mode(n,a,b,c,sc,off,p,min(deg[i],deg[j]),max(deg[i],deg[j]))
  def possible(i,j):return pm(min(i,j),max(i,j))
  self.bad_basis=any(not possible(i,j) for i,j in combinations(B,2))
  if self.bad_basis:return
  self.sel=[i for i in range(len(v)) if all(i==j or possible(i,j) for j in B)]
  assert set(B)<=set(self.sel)
  self.B=[self.sel.index(i) for i in B]
  self.degs=[deg[i] for i in self.sel]
  self.z=[tuple(exact(x-off0,sc) for x in v[i]) for i in self.sel]
  sel=self.sel
  @lru_cache(maxsize=None)
  def get(i,j):return possible(sel[i],sel[j])
  class Row:
   def __init__(self,i):self.i=i
   def __getitem__(self,j):return get(min(self.i,j),max(self.i,j))
  self.mode=[Row(i) for i in range(len(sel))]
  self.A=[[int(e==d),int(e==h),*w,*(w[i]*w[j] for i,j in pairs)] for e,w in zip(self.degs,self.z)]
  rhs=[n-H,H,*([exact(-n*off0,sc)]*r),*(exact(S*G[i][j]+n*off0**2,sc**2) for i,j in pairs)]
  self.b=[x-sum(self.A[j][i] for j in self.B) for i,x in enumerate(rhs)]
  self.caps=[]
  for position,j in enumerate(self.sel):
   e=deg[j]
   norm=sc*(e*e+e-(b+c)*e+b*c)-off
   assert norm>0
   u=(S*norm-dot(v[j],v[j]))//(norm*norm)
   u=min(u,self.b[t[j]])
   if not self.mode[position][position]:
    u=min(u,1-int(position in self.B))
   self.caps.append(u)
 def augmented(self,K):
  r=self.r;I=sorted(K);assert set(self.B)<=K
  links=[(u,i,j,self.mode[i][j]==3) for u,i in enumerate(self.B) for j in I if self.mode[i][j]&2]
  L=len(self.b);K0=L+r*(r+1);dim=K0+len(links)
  A=[self.A[j]+[0]*(dim-L) for j in I]
  b=self.b+sum(([self.degs[i],*((self.degs[i]-self.a)*x-self.mark_shift for x in self.z[i])] for i in self.B),[])
  b += [int(j in self.B)-int(i==j) for _,i,j,_ in links]
  h=[r+1,r+1]+[0]*(L-2)+([1]+[0]*r)*r+[1]*len(links)
  pos={j:i for i,j in enumerate(I)}
  for k,(u,i,j,opt) in enumerate(links):
   row=K0+k;A[pos[j]][row]=-1
   x=[0]*dim;x[L+(r+1)*u:L+(r+1)*(u+1)]=[1,*self.z[j]];x[row]=1;A.append(x)
   if opt:
    x=[0]*dim;x[row]=1;A.append(x)
  start=dim;total=len(I)
  A=[x+[0]*total for x in A]
  for j,i in enumerate(I):
   A[j][start+j]=1
   x=[0]*(start+total);x[start+j]=1;A.append(x)
  b += [self.caps[i] for i in I]
  h += [1]*total
  return A,b,h

def compact(P):
 r=P.r;L=len(P.b)
 A=[]
 basis={j:i for i,j in enumerate(P.B)}
 b=P.b+sum(([P.degs[i],*((P.degs[i]-P.a)*x-P.mark_shift for x in P.z[i])] for i in P.B),[])+[1]*r
 for j in range(len(P.A)):
  pos=basis.get(j)
  for fixed in (False,True) if pos is not None else (False,):
   for mask in range(1<<r):
    bit=[(mask>>i)&1 for i in range(r)]
    if not all((not e) if fixed and i==pos else (P.mode[u][j]>>e)&1
               for i,(u,e) in enumerate(zip(P.B,bit))):
     continue
    header=[0]*L if fixed else P.A[j]
    marked=[int(fixed and i==pos) for i in range(r)]
    A.append(header+sum(([e,*[e*v for v in P.z[j]]] for e in bit),[])+marked)
 return A,b

def compact_extra(P):
 r=P.r;L=len(P.b)
 pairs=list(combinations(range(r),2))
 basis={j:i for i,j in enumerate(P.B)}
 _,n,d,h,a,b,c,H=CASES[sys.argv[1]]
 z=F(b*c,n);sc=z.denominator;off=z.numerator
 shift=(-off)%sc
 con=[exact(sc*P.z[P.B[i]][j]+shift+off,sc) for i,j in pairs]
 rhs=P.b+sum(([P.degs[i],*((P.degs[i]-P.a)*x-P.mark_shift for x in P.z[i])] for i in P.B),[])+[1]*r
 rhs += [0]*len(pairs)+con+P.caps
 A=[]
 for j in range(len(P.A)):
  pos=basis.get(j)
  for fixed in (False,True) if pos is not None else (False,):
   for mask in range(1<<r):
    bit=[(mask>>i)&1 for i in range(r)]
    if not all((not e) if fixed and i==pos else (P.mode[u][j]>>e)&1
               for i,(u,e) in enumerate(zip(P.B,bit))):
     continue
    head=[0]*L if fixed else P.A[j]
    marked=[int(fixed and i==pos) for i in range(r)]
    sym=[(bit[u]*int(pos==v)-bit[v]*int(pos==u)) if fixed else 0 for u,v in pairs]
    cross=[bit[u]*bit[v]-(int(fixed and pos==v)*bit[u]*(P.degs[P.B[u]]+P.degs[P.B[v]]-b-c))
           for u,v in pairs]
    cap=[int(not fixed and i==j) for i in range(len(P.A))]
    A.append(head+sum(([e,*[e*v for v in P.z[j]]] for e in bit),[])+marked+sym+cross+cap)
 for k in range(len(P.A)):
  A.append([0]*(len(rhs)-len(P.A))+[int(j==k) for j in range(len(P.A))])
 return A,rhs

def sparse_neighbor_check(P,K,y):
 r=P.r;I=sorted(K);base=len(P.b)
 assert set(P.B)<=K
 links=[(u,i,j,P.mode[i][j]==3) for u,i in enumerate(P.B) for j in I if P.mode[i][j]&2]
 start=base+r*(r+1)
 b=P.b+sum(([P.degs[i],*((P.degs[i]-P.a)*x-P.mark_shift for x in P.z[i])] for i in P.B),[])
 b += [int(j in P.B)-int(i==j) for _,i,j,_ in links]
 b += [P.caps[j] for j in I]
 assert len(y)==len(b) and all(type(x) is int for x in y)
 assert dot(y,b)<0
 accum={j:0 for j in I}
 for k,(u,i,j,opt) in enumerate(links):
  a=y[start+k]
  off=base+u*(r+1)
  assert a+y[off]+dot(y[off+1:off+r+1],P.z[j])>=0
  if opt:assert a>=0
  accum[j]+=a
 for q,j in zip(y[start+len(links):],I):
  assert q>=0 and dot(y[:base],P.A[j])-accum[j]+q>=0

def check(P,nodes):
 if nodes==[['basis']]:
  assert P.bad_basis
  return
 assert not P.bad_basis
 seen={}
 def visit(idx,K,T):
  assert 0<=idx<len(nodes)
  if idx in seen:
   assert seen[idx]==(K,T)
   return
  seen[idx]=(K,T)
  node=nodes[idx];tag=node[0]
  if tag=='s':
   Q,Ks=node[1:]
   assert len(Q)>=2 and len(Q)==len(Ks) and len(set(Q))==len(Q) and set(Q)<=K-T
   assert all(not P.mode[i][j] for i,j in combinations(Q,2))
   for j,u in zip(Q,Ks):
    assert 0<=u<idx
    visit(u,(K-set(Q))|{j},T)
  elif tag=='t':
   Q,Ks=node[1:]
   assert len(Q)>=1 and len(Ks)==len(Q)+1 and len(set(Q))==len(Q)
   assert set(Q)<=K-T-set(P.B)
   assert all(not P.mode[i][j] for i,j in combinations(Q,2))
   assert all(0<=u<idx for u in Ks)
   visit(Ks[0],K-set(Q),T)
   for j,u in zip(Q,Ks[1:]):
    K1=frozenset(i for i in K if i==j or P.mode[i][j])
    assert T<=K1 and set(P.B)<=K1
    visit(u,K1,T|{j})
  elif tag=='n' and not T:
   sparse_neighbor_check(P,K,node[1])
  elif tag=='p':
   assert not T and K==frozenset(range(len(P.A)))
   A,b=compact(P);y=node[1]
   assert len(y)==len(b) and all(type(x) is int for x in y)
   assert dot(y,b)<0 and all(dot(y,a)>=0 for a in A)
  elif tag=='q':
   assert not T and K==frozenset(range(len(P.A)))
   A,b=compact_extra(P);y=node[1]
   assert len(y)==len(b) and all(type(x) is int for x in y)
   assert dot(y,b)<0 and all(dot(y,a)>=0 for a in A)
  else:
   y=node[1];I=sorted(K)
   if tag=='m':A,b=[P.A[i] for i in I],P.b
   elif tag=='n':A,b,_=P.augmented(K)
   else:raise AssertionError(tag)
   b=[x-sum(A[I.index(t)][j] for t in T) for j,x in enumerate(b)]
   assert len(y)==len(b) and all(type(v) is int for v in y)
   assert dot(y,b)<0 and all(dot(y,x)>=0 for x in A)
 visit(len(nodes)-1,frozenset(range(len(P.A))),frozenset())
 assert len(seen)==len(nodes)

def generate(P,budget,seconds):
 if P.bad_basis:return 'CLOSED',1,[['basis']]
 import numpy as np
 from scipy.optimize import linprog
 nodes=[];memo={};sep_cache=[];t0=monotonic();steps=0
 class Enemies:
  def __init__(self):self.cache={}
  def __getitem__(self,i):
   if i not in self.cache:self.cache[i]={j for j in range(len(P.A)) if i!=j and not P.mode[i][j]}
   return self.cache[i]
 E=Enemies()
 def solve(A,b):
  return linprog(np.zeros(len(A)),A_eq=np.array(A).T,b_eq=b,bounds=(0,None),method='highs')
 def sep(A,b,h):
  res=linprog(np.array(b,float),A_ub=-np.array(A,float),b_ub=np.zeros(len(A)),bounds=[(-1,1)]*len(b),method='highs')
  if not res.success or res.fun>=-1e-10:raise RuntimeError('NO-CERT')
  delta=-res.fun/(4*(abs(dot(h,b))+1))
  z=[float(u)+delta*v for u,v in zip(res.x,h)]
  for s in (10**3,10**5,10**7,10**9,10**11,10**13):
   y=[round(s*u) for u in z]
   if dot(y,b)<0 and all(dot(y,x)>=0 for x in A):return y
  raise RuntimeError('NO-CERT')
 def add(K,node):
  r=len(nodes);nodes.append(node);memo[K]=r;return r
 def branch(K,T):
  nonlocal steps
  key=(K,T)
  if key in memo:return memo[key]
  steps+=1
  if steps>budget or monotonic()-t0>seconds:raise RuntimeError('LIMIT')
  I=sorted(K);pos={j:i for i,j in enumerate(I)}
  def shifted(A,b):
   return [x-sum(A[pos[j]][i] for j in T) for i,x in enumerate(b)]
  A=[P.A[i] for i in I];b=shifted(A,P.b);res=solve(A,b)
  if res.status==2:return add(key,('m',sep(A,b,[1,1]+[0]*(len(b)-2))))
  if not res.success:raise RuntimeError('SOLVER')
  def split(x):
   S={j:v for j,v in zip(I,x) if v>1e-7 and j not in T}
   u=max(((v*S[j],i,j) for i,v in S.items() for j in E[i]&S.keys()),default=None)
   if u is None:return []
   _,i,j=u;Q=[i,j];M=E[i]&E[j]&S.keys()
   while M:
    q=max(M,key=lambda q:(S[q],q));Q.append(q);M&=E[q]
   return Q
  Q=split(res.x)
  if not Q or steps==1 or (len(K)<150 and steps%11==0):
   A,b,h=P.augmented(K);b=shifted(A,b);res=solve(A,b)
   if res.status==2:return add(key,('n',sep(A,b,h)))
   if not res.success:raise RuntimeError('SOLVER-NEIGHBOR')
   Q=split(res.x[:len(I)])
   if not Q:raise RuntimeError('REAL-OPEN')
  children=[branch(K-set(Q),T)]
  children += [branch(K-E[j],T|{j}) for j in Q]
  return add(key,('t',Q,children))
 try: branch(frozenset(range(len(P.A))),frozenset())
 except RuntimeError as e:return str(e),steps,None
 check(P,nodes)
 return 'CLOSED',steps,nodes

def read_input(row):
 a=list(map(int,row.split()))
 return a[0],Problem(a[1:])
if __name__=='__main__':
 if sys.argv[2]=='gen':
  budget=int(sys.argv[3]);seconds=float(sys.argv[4])
  for row in sys.stdin:
   i,P=read_input(row);s,k,n=generate(P,budget,seconds)
   print(json.dumps([i,n] if n else [i,s,k],separators=(',',':')),
         file=sys.stdout if n else sys.stderr,flush=True)
 elif sys.argv[2]=='verify':
  with (lzma.open if sys.argv[3].endswith(".xz") else gzip.open)(sys.argv[3],"rt") as f:
   p=next(f,None);n=c=nn=0
   for row in sys.stdin:
    a=list(map(int,row.split()));n+=1
    if p is None:continue
    j,nodes=json.loads(p);assert a[0]<=j
    if a[0]!=j:continue
    check(Problem(a[1:]),nodes);c+=1;nn+=len(nodes);p=next(f,None)
   assert p is None
   print(f'bases={n}; exact exclusions={c}; residual={n-c}; branch nodes={nn}')
 else:raise SystemExit('use gen or verify')
