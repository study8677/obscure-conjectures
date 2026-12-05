"""Exact replay of nonnegative-moment exclusion certificates for order 220."""
import gzip, json, lzma, sys
from itertools import combinations, combinations_with_replacement
from time import monotonic
pairs=list(combinations_with_replacement(range(4),2))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def det3(g):
 return dot(g[0],(g[1][1]*g[2][2]-g[1][2]*g[2][1],g[1][2]*g[2][0]-g[1][0]*g[2][2],g[1][0]*g[2][1]-g[1][1]*g[2][0]))
def modes(p,d,f):
 if (p+18)%5:return 0
 out=0
 for e in (0,1):
  w=(p+18)//5+(d+f-57)*e
  if not 0<=w<=min(d,f)-e:continue
  for b,c in ((24,33),(5,33),(5,24)):
   X=220*(w-(d+f-b-c)*e)-b*c
   diag=lambda q:220*(q*q+q-(b+c)*q+b*c)-b*c
   if X*X>diag(d)*diag(f):break
  else:out|=1<<e
 return out
class Problem:
 def __init__(self,a):
  g=[a[i:i+4] for i in range(0,16,4)];D,k,L,H=a[16:20]
  assert len(a)==20+4*(L+H)
  v=[tuple(a[i:i+4]) for i in range(20,len(a),4)]+list(map(tuple,g))
  t=[0]*L+[1]*H+[0]*k+[1]*(4-k)
  Q=[[(-1)**(i+j)*det3([[g[r][q] for q in range(4) if q!=i] for r in range(4) if r!=j]) for j in range(4)] for i in range(4)]
  assert dot(g[0],Q[0])==D and D>0
  W=[tuple(dot(row,x) for row in Q) for x in v]
  def possible(i,j):
   w=dot(v[i],W[j])
   return modes(w//D,30+t[i],30+t[j]) if w%D==0 else 0
  B=range(len(v)-4,len(v))
  self.sel=[i for i in range(len(v)) if all(i==j or possible(i,j) for j in B)]
  assert set(B)<=set(self.sel)
  self.B=[self.sel.index(i) for i in B]
  self.t=[t[i] for i in self.sel]
  self.z=[tuple((x-2)//5 for x in v[i]) for i in self.sel]
  self.mode=[[possible(i,j) for j in self.sel] for i in self.sel]
  self.A=[[int(d==0),int(d==1),*w,*(w[i]*w[j] for i,j in pairs)] for d,w in zip(self.t,self.z)]
  rhs=[164,56,-88,-88,-88,-88,*((2660*g[i][j]+880)//25 for i,j in pairs)]
  self.b=[x-sum(self.A[j][i] for j in self.B) for i,x in enumerate(rhs)]
 def augmented(self,K):
  I=sorted(K);assert set(self.B)<=K
  links=[(u,i,j,self.mode[i][j]==3) for u,i in enumerate(self.B) for j in I if self.mode[i][j]&2]
  dim=36+len(links)
  A=[self.A[j]+[0]*(dim-16) for j in I]
  b=self.b+sum(([30+self.t[i],*((25+self.t[i])*x-2 for x in self.z[i])] for i in self.B),[])
  b += [int(j in self.B)-int(i==j) for _,i,j,_ in links]
  h=[5,5]+[0]*14+[1,0,0,0,0]*4+[1]*len(links)
  pos={j:i for i,j in enumerate(I)}
  for k,(u,i,j,opt) in enumerate(links):
   row=36+k;A[pos[j]][row]=-1
   x=[0]*dim;x[16+5*u:21+5*u]=[1,*self.z[j]];x[row]=1;A.append(x)
   if opt:
    x=[0]*dim;x[row]=1;A.append(x)
  return A,b,h

def check(P,nodes):
 seen={}
 def visit(idx,K):
  assert 0<=idx<len(nodes)
  if idx in seen:
   assert seen[idx]==K
   return
  seen[idx]=K
  node=nodes[idx];tag=node[0]
  if tag=='s':
   Q,Ks=node[1:]
   assert len(Q)>=2 and len(Q)==len(Ks) and len(set(Q))==len(Q) and set(Q)<=K
   assert all(not P.mode[i][j] for i,j in combinations(Q,2))
   for j,u in zip(Q,Ks):
    assert 0<=u<idx
    visit(u,(K-set(Q))|{j})
  else:
   y=node[1]
   if tag=='m':A,b=[P.A[i] for i in sorted(K)],P.b
   elif tag=='n':A,b,_=P.augmented(K)
   else:raise AssertionError(tag)
   assert len(y)==len(b) and all(type(v) is int for v in y)
   assert dot(y,b)<0 and all(dot(y,x)>=0 for x in A)
 visit(len(nodes)-1,frozenset(range(len(P.A))))
 assert len(seen)==len(nodes)

def generate(P,budget,seconds):
 import numpy as np
 from scipy.optimize import linprog
 nodes=[];memo={};sep_cache=[];t0=monotonic();steps=0
 E=[{j for j in range(len(P.A)) if i!=j and not P.mode[i][j]} for i in range(len(P.A))]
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
 def branch(K):
  nonlocal steps
  if K in memo:return memo[K]
  steps+=1
  if steps>budget or monotonic()-t0>seconds:raise RuntimeError('LIMIT')
  for y,bad in sep_cache:
   if not K&bad:return add(K,('m',y))
  I=sorted(K);A=[P.A[i] for i in I];res=solve(A,P.b)
  if res.status==2:
   y=sep(A,P.b,[1,1]+[0]*14)
   sep_cache.append((y,{j for j,x in enumerate(P.A) if dot(y,x)<0}))
   return add(K,('m',y))
  if not res.success:raise RuntimeError('SOLVER')
  def split(x):
   S={j:v for j,v in zip(I,x) if v>1e-7}
   u=max(((v*S[j],i,j) for i,v in S.items() for j in E[i]&S.keys()),default=None)
   if u is None:return []
   _,i,j=u;Q=[i,j];M=E[i]&E[j]&S.keys()
   while M:
    q=max(M,key=lambda q:(S[q],q));Q.append(q);M&=E[q]
   return Q
  Q=split(res.x)
  if not Q:
   A,b,h=P.augmented(K);res=solve(A,b)
   if res.status==2:return add(K,('n',sep(A,b,h)))
   if not res.success:raise RuntimeError('SOLVER-NEIGHBOR')
   Q=split(res.x[:len(I)])
   if not Q:raise RuntimeError('REAL-OPEN')
  K0=K-set(Q)
  return add(K,('s',Q,[branch(K0|{j}) for j in Q]))
 try: branch(frozenset(range(len(P.A))))
 except RuntimeError as e:return str(e),steps,None
 check(P,nodes)
 return 'CLOSED',steps,nodes

def read_input(row):
 a=list(map(int,row.split()))
 return a[0],Problem(a[1:])
if __name__=='__main__':
 if sys.argv[1]=='gen':
  budget=int(sys.argv[2]);seconds=float(sys.argv[3])
  for row in sys.stdin:
   i,P=read_input(row);s,k,n=generate(P,budget,seconds)
   print(json.dumps([i,n] if n else [i,s,k],separators=(',',':')),
         file=sys.stdout if n else sys.stderr,flush=True)
 elif sys.argv[1]=='verify':
  with (lzma.open if sys.argv[2].endswith(".xz") else gzip.open)(sys.argv[2],"rt") as f:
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
