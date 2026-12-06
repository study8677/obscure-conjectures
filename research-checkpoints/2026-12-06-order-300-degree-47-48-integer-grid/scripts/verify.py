"""Exact replay of nonnegative-moment exclusion certificates for order 243."""
import gzip, json, lzma, sys
from itertools import combinations, combinations_with_replacement
from time import monotonic
from fractions import Fraction as F
CASES={'24-25':(3,224,24,25,2,20,28,86),'32-33':(3,224,32,33,2,28,36,38),'37-38':(4,224,37,38,8,28,40,180),'39-40':(4,224,39,40,6,32,42,176),'225-27-28':(3,225,27,28,6,20,30,43),'225-51-52':(3,225,51,52,5,45,54,177),'225-27-root5':(4,225,27,28,5,21,30,41),'225-27-root6':(4,225,27,28,6,20,30,99),'225-36-37':(4,225,36,37,5,30,39,104),'220reg':(4,220,30,31,5,24,33,56)}
CASES.update({'232-35-38': (4, 232, 35, 38, 5, 29, 40, 224), '234-30-34': (4, 234, 30, 34, 3, 26, 36, 214)})
CASES.update({'243-22-24-2-200': (2, 243, 22, 24, 2, 18, 27, 200), '243-22-25-3-80': (2, 243, 22, 25, 3, 18, 27, 80), '243-22-25-3-120': (3, 243, 22, 25, 3, 18, 27, 120), '243-23-24-3-159': (2, 243, 23, 24, 3, 18, 27, 159), '243-31-32-1-119': (2, 243, 31, 32, 1, 27, 36, 119), '243-31-34-3-75': (3, 243, 31, 34, 3, 27, 36, 75), '243-32-33-3-144': (3, 243, 32, 33, 3, 27, 36, 144), '243-32-34-4-33': (3, 243, 32, 34, 4, 27, 36, 33), '243-37-38-9-55': (2, 243, 37, 38, 9, 27, 40, 55), '243-40-43-3-102': (3, 243, 40, 43, 3, 36, 45, 102), '243-41-42-3-225': (3, 243, 41, 42, 3, 36, 45, 225), '243-46-52-3-158': (2, 243, 46, 52, 3, 42, 54, 158), '243-48-52-2-231': (3, 243, 48, 52, 2, 45, 54, 231), '243-49-50-1-47': (2, 243, 49, 50, 1, 45, 54, 47), '243-49-52-3-201': (3, 243, 49, 52, 3, 45, 54, 201), '243-58-60-2-128': (2, 243, 58, 60, 2, 54, 63, 128), '243-58-61-3-32': (2, 243, 58, 61, 3, 54, 63, 32), '243-58-64-3-204': (2, 243, 58, 64, 3, 54, 66, 204), '243-59-60-3-15': (2, 243, 59, 60, 3, 54, 63, 15), '243-61-64-6-167': (2, 243, 61, 64, 6, 54, 66, 167), '243-67-70-3-155': (2, 243, 67, 70, 3, 63, 72, 155)})
CASES.update({'250-44-47-2-108': (2, 250, 44, 47, 2, 40, 50, 108), '250-45-47-5-237': (2, 250, 45, 47, 5, 38, 50, 237), '250-45-48-4-26': (2, 250, 45, 48, 4, 40, 50, 26), '250-54-57-2-178': (2, 250, 54, 57, 2, 50, 60, 178), '250-55-57-3-143': (2, 250, 55, 57, 3, 50, 60, 143), '250-56-57-4-38': (2, 250, 56, 57, 4, 50, 60, 38), '250-57-58-6-188': (3, 250, 57, 58, 6, 50, 60, 188), '250-66-68-5-85': (2, 250, 66, 68, 5, 60, 70, 85)})
CASES.update({'276-40-42-1-195': (2, 276, 40, 42, 1, 36, 46, 195), '276-41-42-2-116': (2, 276, 41, 42, 2, 36, 46, 116), '276-42-43-6-174': (2, 276, 42, 43, 6, 34, 46, 174), '276-54-55-6-126': (2, 276, 54, 55, 6, 46, 58, 126), '280-62-63-5-100': (3, 280, 62, 63, 5, 56, 65, 100), '280-64-67-2-148': (2, 280, 64, 67, 2, 60, 70, 148), '280-75-78-4-136': (2, 280, 75, 78, 4, 70, 80, 136), '280-76-77-4-268': (2, 280, 76, 77, 4, 70, 80, 268), '280-81-82-10-132': (2, 280, 81, 82, 10, 70, 84, 132), '280-87-88-2-76': (2, 280, 87, 88, 2, 84, 90, 76)})
CASES.update({'284-64-68-2-255': (2, 284, 64, 68, 2, 60, 71, 255), '285-27-28-7-117': (4, 285, 27, 28, 7, 19, 30, 117), '285-42-48-3-130': (2, 285, 42, 48, 3, 38, 50, 130), '285-44-46-5-180': (4, 285, 44, 46, 5, 38, 48, 180), '285-49-54-2-245': (2, 285, 49, 54, 2, 45, 57, 245), '285-52-54-5-188': (2, 285, 52, 54, 5, 45, 57, 188), '285-53-54-6-93': (2, 285, 53, 54, 6, 45, 57, 93), '285-54-55-5-284': (4, 285, 54, 55, 5, 48, 57, 284), '285-72-74-6-55': (2, 285, 72, 74, 6, 65, 76, 55)})
CASES.update({'288-33-34-8-4': (2, 288, 33, 34, 8, 24, 36, 4), '288-37-39-3-25': (2, 288, 37, 39, 3, 32, 42, 25), '288-43-45-5-209': (2, 288, 43, 45, 5, 36, 48, 209), '288-44-45-6-132': (2, 288, 44, 45, 6, 36, 48, 132), '288-49-52-4-122': (3, 288, 49, 52, 4, 44, 54, 122), '288-50-51-8-278': (2, 288, 50, 51, 8, 40, 54, 278), '288-55-57-5-185': (2, 288, 55, 57, 5, 48, 60, 185), '288-56-57-6-84': (2, 288, 56, 57, 6, 48, 60, 84), '288-57-58-8-60': (3, 288, 57, 58, 8, 48, 60, 60), '288-61-62-12-40': (2, 288, 61, 62, 12, 48, 64, 40), '288-61-62-12-196': (3, 288, 61, 62, 12, 48, 64, 196), '288-68-69-6-180': (2, 288, 68, 69, 6, 60, 72, 180), '288-71-73-6-35': (2, 288, 71, 73, 6, 64, 75, 35), '288-79-82-6-204': (2, 288, 79, 82, 6, 72, 84, 204), '288-81-82-12-140': (2, 288, 81, 82, 12, 68, 84, 140), '288-81-82-8-28': (2, 288, 81, 82, 8, 72, 84, 28)})
CASES.update({'294-51-52-7-180': (2, 294, 51, 52, 7, 42, 55, 180), '294-67-68-3-100': (3, 294, 67, 68, 3, 63, 70, 100), '294-80-82-7-139': (2, 294, 80, 82, 7, 72, 84, 139), '294-86-89-1-80': (2, 294, 86, 89, 1, 84, 91, 80)})
CASES.update({'297-28-31-3-34': (3, 297, 28, 31, 3, 24, 33, 34), '297-29-30-3-3': (3, 297, 29, 30, 3, 24, 33, 3), '297-40-42-5-224': (2, 297, 40, 42, 5, 33, 45, 224), '297-41-42-6-153': (2, 297, 41, 42, 6, 33, 45, 153), '297-50-52-3-267': (3, 297, 50, 52, 3, 45, 55, 267)})
CASES.update({'300-26-27-4-208': (2, 300, 26, 27, 4, 20, 30, 208), '300-34-36-1-231': (2, 300, 34, 36, 1, 30, 40, 231), '300-34-37-2-232': (3, 300, 34, 37, 2, 30, 40, 232), '300-35-36-2-164': (2, 300, 35, 36, 2, 30, 40, 164), '300-35-37-3-33': (2, 300, 35, 37, 3, 30, 40, 33), '300-35-38-4-6': (2, 300, 35, 38, 4, 30, 40, 6), '300-36-37-4-102': (3, 300, 36, 37, 4, 30, 40, 102), '300-41-42-4-72': (3, 300, 41, 42, 4, 35, 45, 72), '300-47-48-10-72': (3, 300, 47, 48, 10, 36, 50, 72), '300-50-53-4-104': (3, 300, 50, 53, 4, 45, 55, 104), '300-51-52-4-162': (3, 300, 51, 52, 4, 45, 55, 162), '300-55-57-5-161': (2, 300, 55, 57, 5, 48, 60, 161), '300-55-58-4-144': (3, 300, 55, 58, 4, 50, 60, 144), '300-56-57-4-282': (3, 300, 56, 57, 4, 50, 60, 282), '300-64-66-1-171': (2, 300, 64, 66, 1, 60, 70, 171), '300-65-66-2-44': (2, 300, 65, 66, 2, 60, 70, 44), '300-67-68-6-128': (3, 300, 67, 68, 6, 60, 70, 128), '300-67-69-5-209': (2, 300, 67, 69, 5, 60, 72, 209), '300-75-77-3-153': (2, 300, 75, 77, 3, 70, 80, 153), '300-75-78-5-108': (2, 300, 75, 78, 5, 69, 80, 108), '300-86-88-5-135': (2, 300, 86, 88, 5, 80, 90, 135)})
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def det(g):
 if not g:return 1
 return sum((-1)**i*e*det([r[:i]+r[i+1:] for r in g[1:]]) for i,e in enumerate(g[0]))
def exact(x,y):
 assert x%y==0
 return x//y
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
  def possible(i,j):
   p=dot(v[i],W[j])
   if p%D:return 0
   p=p//D
   if (p+off)%sc:return 0
   m=0;x,y=deg[i],deg[j]
   for e in (0,1):
    w=(p+off)//sc+(x+y-b-c)*e
    if not 0<=w<=min(x,y)-e:continue
    for i1,i2 in ((b,c),(a,c),(a,b)):
     X=n*(w-(x+y-i1-i2)*e)-i1*i2
     dg=lambda q:n*(q*q+q-(i1+i2)*q+i1*i2)-i1*i2
     if X*X>dg(x)*dg(y):break
    else:m|=1<<e
   return m
  B=list(range(len(v)-r,len(v)))
  self.bad_basis=any(not possible(i,j) for i,j in combinations(B,2))
  if self.bad_basis:return
  self.sel=[i for i in range(len(v)) if all(i==j or possible(i,j) for j in B)]
  assert set(B)<=set(self.sel)
  self.B=[self.sel.index(i) for i in B]
  self.degs=[deg[i] for i in self.sel]
  self.z=[tuple(exact(x-off0,sc) for x in v[i]) for i in self.sel]
  self.mode=[[possible(i,j) for j in self.sel] for i in self.sel]
  self.A=[[int(e==d),int(e==h),*w,*(w[i]*w[j] for i,j in pairs)] for e,w in zip(self.degs,self.z)]
  rhs=[n-H,H,*([exact(-n*off0,sc)]*r),*(exact(S*G[i][j]+n*off0**2,sc**2) for i,j in pairs)]
  self.b=[x-sum(self.A[j][i] for j in self.B) for i,x in enumerate(rhs)]
  self.caps=[]
  for position,j in enumerate(self.sel):
   e=deg[j]
   norm=sc*(e*e+e-(b+c)*e+b*c)-off
   assert norm>=0
   u=(S*norm-dot(v[j],v[j]))//(norm*norm) if norm else self.b[t[j]]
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

def cut_form(A,b,j,q,sgn):
 assert 0<=j<len(A) and sgn in (-1,1)
 return [x+[int(i==j)] for i,x in enumerate(A)]+[[0]*len(b)+[sgn]],b+[q]

def check_integer(A,b,node):
 if node[0]=='f':
  y=node[1]
  assert len(y)==len(b) and all(type(t) is int for t in y)
  assert dot(y,b)<0 and all(dot(y,c)>=0 for c in A)
  return
 tag,j,f,low,up=node
 assert tag=='b' and type(j) is int and type(f) is int and f>=0
 C,v=cut_form(A,b,j,f,1)
 check_integer(C,v,low)
 C,v=cut_form(A,b,j,f+1,-1)
 check_integer(C,v,up)

def verify_grid(P,I,T,A,b,node):
 from itertools import product
 from math import lcm
 _,bounds,certs=node
 assert len(bounds)==len(certs)==len(I)
 for j,((lo,hi),(lower,upper)) in enumerate(zip(bounds,certs)):
  assert type(lo)is int and type(hi)is int and 0<=lo<=hi
  if lo:
   CC,bb=cut_form(A,b,j,lo-1,1)
   check_integer(CC,bb,['f',lower])
  else:
   assert lower is None
  CC,bb=cut_form(A,b,j,hi+1,-1)
  check_integer(CC,bb,['f',upper])
 M=[[F(P.A[i][j]) for i in I]+[F(v-sum(P.A[i][j] for i in T))] for j,v in enumerate(P.b)]
 rows=len(M);cols=len(I);pivot=[]
 for j in range(cols):
  k=next((i for i in range(len(pivot),rows) if M[i][j]),None)
  if k is None:continue
  p=len(pivot);M[p],M[k]=M[k],M[p]
  z=M[p][j];M[p]=[v/z for v in M[p]]
  for i in range(rows):
   if i!=p and M[i][j]:
    z=M[i][j];M[i]=[a-z*b for a,b in zip(M[i],M[p])]
  pivot.append(j)
 if any(not any(row[:-1]) and row[-1] for row in M):return
 free=[j for j in range(cols) if j not in pivot]
 r=[]
 for i,j in enumerate(pivot):
  den=lcm(*(M[i][k].denominator for k in free+[cols]))
  r.append((j,den,int(M[i][-1]*den),[int(M[i][k]*den)for k in free]))
 for tup in product(*(range(bounds[j][0],bounds[j][1]+1)for j in free)):
  for j,den,off,w in r:
   num=off-sum(v*t for v,t in zip(w,tup))
   if num%den or not bounds[j][0]<=num//den<=bounds[j][1]:break
  else:raise AssertionError("nonempty integer population grid")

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
  else:
   y=node[1];I=sorted(K)
   if tag=='m':A,b=[P.A[i] for i in I],P.b
   elif tag in ('n','q','i','g'):A,b,_=P.augmented(K)
   else:raise AssertionError(tag)
   b=[x-sum(A[I.index(t)][j] for t in T) for j,x in enumerate(b)]
   if tag=='g':
    verify_grid(P,I,T,A,b,node)
    return
   if tag=='i':
    check_integer(A,b,y)
    return
   assert len(y)==len(b) and all(type(v) is int for v in y)
   if tag=='q':
    mod=node[2]
    assert type(mod) is int and mod>=2
    assert dot(y,b)%mod!=0 and all(dot(y,x)%mod==0 for x in A)
   else:
    assert dot(y,b)<0 and all(dot(y,x)>=0 for x in A)
 visit(len(nodes)-1,frozenset(range(len(P.A))),frozenset())
 assert len(seen)==len(nodes)

def mod_sep(A,b):
 N=len(b)
 for p in (2,3,5,7,11,13,17,19,23,29,31):
  R=[[int(v)%p for v in row]+[int(i==j) for j in range(N)] for i,row in enumerate(zip(*A,b))]
  n=len(A);k0=0
  for j in range(n):
   k=next((k for k in range(k0,N) if R[k][j]),None)
   if k is None:continue
   R[k],R[k0]=R[k0],R[k]
   R[k0]=[x*pow(R[k0][j],-1,p)%p for x in R[k0]]
   for q in range(k0+1,N):
    if R[q][j]:
     z=R[q][j];R[q]=[(x-z*y)%p for x,y in zip(R[q],R[k0])]
   k0+=1
  for row in R[k0:]:
   if not any(row[:n]) and row[n]:
    y=row[n+1:]
    assert dot(y,b)%p and all(dot(y,x)%p==0 for x in A)
    return y,p
 return None

def generate(P,budget,seconds):
 if P.bad_basis:return 'CLOSED',1,[['basis']]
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
 def integer_tree(A,b,h):
  from math import floor
  count=0
  def step(A,b,h,depth):
   nonlocal count
   count+=1
   if count>1000 or depth>80 or monotonic()-t0>seconds:raise RuntimeError('INTEGER-LIMIT')
   res=solve(A,b)
   if res.status==2:return ['f',sep(A,b,h)]
   if not res.success:raise RuntimeError('INTEGER-SOLVER')
   opts=[(abs(x-round(x)),i,x) for i,x in enumerate(res.x) if abs(x-round(x))>1e-6]
   if not opts:raise RuntimeError('INTEGER-OPEN')
   _,j,x=max(opts)
   f=floor(x)
   AA,bb=cut_form(A,b,j,f,1)
   ll=step(AA,bb,[2*v for v in h]+[1],depth+1)
   AA,bb=cut_form(A,b,j,f+1,-1)
   rr=step(AA,bb,[2*v for v in h]+[-1],depth+1)
   return ['b',j,f,ll,rr]
  cert=step(A,b,h,0)
  check_integer(A,b,cert)
  return cert

 def grid(I,T,A,b,h):
  from math import ceil,floor
  bounds=[];certs=[]
  for j in range(len(I)):
   v=np.zeros(len(A));v[j]=1
   lo=linprog(v,A_eq=np.array(A).T,b_eq=b,bounds=(0,None),method='highs')
   hi=linprog(-v,A_eq=np.array(A).T,b_eq=b,bounds=(0,None),method='highs')
   if not lo.success or not hi.success:raise RuntimeError("GRID-LP")
   a=ceil(lo.fun-1e-7);z=floor(-hi.fun+1e-7)
   if a>z or a<0:raise RuntimeError("GRID-GAP")
   A0,b0=cut_form(A,b,j,a-1,1)
   A1,b1=cut_form(A,b,j,z+1,-1)
   c0=sep(A0,b0,[2*w for w in h]+[1]) if a else None
   c1=sep(A1,b1,[2*w for w in h]+[-1])
   bounds.append((a,z));certs.append((c0,c1))
  node=('g',bounds,certs)
  try:verify_grid(P,I,T,A,b,node)
  except AssertionError:raise RuntimeError("GRID-OPEN")
  return node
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
   if not Q:
    cert=mod_sep(A,b)
    if cert is None:return add(key,grid(I,T,A,b,h))
    return add(key,('q',*cert))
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
