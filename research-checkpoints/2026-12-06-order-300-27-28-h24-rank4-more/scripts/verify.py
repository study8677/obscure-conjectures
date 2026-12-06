"""Exact replay of nonnegative-moment exclusion certificates for order 243."""
import gzip, json, lzma, sys
from pathlib import Path
from itertools import combinations, combinations_with_replacement
from time import monotonic
from fractions import Fraction as F
CASES={'300-27-28-6-24':(4,300,27,28,6,20,30,24)}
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
 def augmented(self,K,T=()):
  r=self.r;I=sorted(K);assert set(self.B)<=K and set(T)<=K
  marks=self.B+sorted(set(T)-set(self.B))
  links=[(u,i,j,self.mode[i][j]==3) for u,i in enumerate(marks) for j in I if self.mode[i][j]&2]
  L=len(self.b);K0=L+len(marks)*(r+1);dim=K0+len(links)
  A=[self.A[j]+[0]*(dim-L) for j in I]
  b=self.b+sum(([self.degs[i],*((self.degs[i]-self.a)*x-self.mark_shift for x in self.z[i])] for i in marks),[])
  b += [int(j in self.B)-int(i==j) for _,i,j,_ in links]
  h=[len(marks)+1,len(marks)+1]+[0]*(L-2)+([1]+[0]*r)*len(marks)+[1]*len(links)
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

def population_box(P,I,T,bounds):
 from itertools import product
 from math import lcm
 n=len(I);order=sorted(range(n),key=lambda j:bounds[j][1]-bounds[j][0],reverse=True)
 M=[[F(P.A[I[k]][j])for k in order]+[F(x-sum(P.A[t][j]for t in T))] for j,x in enumerate(P.b)]
 p=[]
 for j in range(n):
  k=next((i for i in range(len(p),len(M)) if M[i][j]),None)
  if k is None:continue
  a=len(p);M[a],M[k]=M[k],M[a]; z=M[a][j];M[a]=[x/z for x in M[a]]
  for i in range(len(M)):
   if i!=a and M[i][j]:
    z=M[i][j];M[i]=[x-z*y for x,y in zip(M[i],M[a])]
  p.append(j)
 if any(not any(row[:-1]) and row[-1] for row in M):return
 free=[j for j in range(n)if j not in p]
 forms=[]
 for i,j in enumerate(p):
  d=lcm(*(M[i][k].denominator for k in free+[n]))
  forms.append((j,d,int(M[i][-1]*d),[int(M[i][k]*d)for k in free]))
 for w in product(*(range(bounds[order[j]][0],bounds[order[j]][1]+1)for j in free)):
  Y=[0]*n
  for k,v in zip(free,w):Y[order[k]]=v
  for j,d,c,L in forms:
   x=c-dot(L,w);lo,hi=bounds[order[j]]
   if x%d or not lo<=x//d<=hi:break
   Y[order[j]]=x//d
  else:yield Y

def extend_fixed(A,b,pop):
 return [list(col)+[int(i==j)for j in range(len(pop))]for i,col in enumerate(A)],b+pop

def verify_grid2(P,I,T,A,b,node):
 _,bounds,certs,entries=node
 assert len(bounds)==len(certs)==len(I)
 for j,((lo,hi),(lower,upper)) in enumerate(zip(bounds,certs,strict=True)):
  assert type(lo)is int and type(hi)is int and 0<=lo<=hi
  if lo:
   C,v=cut_form(A,b,j,lo-1,1);check_integer(C,v,['f',lower])
  else:assert lower is None
  C,v=cut_form(A,b,j,hi+1,-1);check_integer(C,v,['f',upper])
 for pop,(w,y) in zip(population_box(P,I,T,bounds),entries,strict=True):
  assert pop==w
  C,v=extend_fixed(A,b,pop);check_integer(C,v,['f',y])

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
   elif tag in ('n','q','i','g','g2'):A,b,_=P.augmented(K,T)
   else:raise AssertionError(tag)
   b=[x-sum(A[I.index(t)][j] for t in T) for j,x in enumerate(b)]
   if tag=='g':
    verify_grid(P,I,T,A,b,node)
    return
   if tag=='g2':
    verify_grid2(P,I,T,A,b,node)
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



if __name__=="__main__":
    from collections import Counter
    c=Path(sys.argv[2])
    raw=b"".join(p.read_bytes() for p in sorted(c.glob('dual-*.gzpart')))
    C=[json.loads(l) for l in gzip.decompress(raw).splitlines()]
    assert all(0<=i<j<659 for (i,_),(j,_) in zip(C,C[1:]))
    D=dict(C); cnt=Counter(); opened=[]; n=0
    prior=(c/'previous.txt').read_text().splitlines()
    assert prior[0]=='Exact basis exclusions: 557 Remaining: 102'
    x=prior[-1].split()
    assert x[:3]==['Remaining','basis','IDs:']
    previous=set(map(int,x[3:]))
    assert len(previous)==102 and set(D)<=previous and len(D)==46
    for i,line in enumerate(sys.stdin):
        n+=1
        if i in D:
            nodes=D.pop(i)
            check(Problem(list(map(int,line.split()))),nodes)
            cnt.update(x[0] for x in nodes)
        elif i in previous:opened.append(i)
    assert n==659 and not D and len(opened)==56
    print("Additional exact basis exclusions:",len(C),"Remaining:",len(opened))
    print("Nodes:",dict(sorted(cnt.items())))
    print("Remaining basis IDs:",*opened)
