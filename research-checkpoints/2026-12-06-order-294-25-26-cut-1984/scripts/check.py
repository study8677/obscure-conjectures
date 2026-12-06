from itertools import product
from sys import argv
H,L=122,172
C=int(argv[1]) if len(argv)>1 else 1986
zmax=376156-189*C
def counts(vals,N,lo,hi):
 d=[k for k in vals if k not in (lo,hi)]
 def rec(i,left,ss,cost,a):
  if i<len(d):
   k=d[i];e=(k-lo)*(k-hi)
   for n in range(min(left,(zmax//7-cost)//e)+1):
    yield from rec(i+1,left-n,ss-k*n,cost+e*n,a+([(k,n)]if n else []))
   return
  r=ss-lo*left
  if r%2==0 and 0<=r<=2*left:
   g=dict(a+[(lo,left-r//2),(hi,r//2)])
   yield cost,tuple(sorted((k,n)for k,n in g.items()if n))
 yield from rec(0,N,C,0,[])
def ext(m,k,groups,source_high,target_high,deg):
 left=m*deg
 data=[(t,n*min(m-int(source_high==target_high and t==k),(26-t if target_high else t) if source_high else (t if target_high else 25-t))) for t,n in groups]
 def fill(data):
  rest=left; val=0
  for t,n in data:
   now=min(rest,n)
   val+=t*now;rest-=now
  return val if rest==0 else None
 return fill(data),fill(data[::-1])
def make_intervals(A,B,source_high):
 out=[]
 for k,m in A:
  di=(26-k if source_high else k)
  dj=(k if source_high else 25-k)
  smin,smax=ext(m,k,A if source_high else B,source_high,True,di)
  tmin,tmax=ext(m,k,B if source_high else A,source_high,False,dj)
  if smin is None or tmin is None:return None
  bias=m*(49-5*k if source_high else -35+6*k)
  lo=bias-smax+tmin
  hi=bias-smin+tmax
  blo=(lo-m+1)//2
  bhi=(hi-m)//2
  if blo>bhi:return None
  out.append((m,blo,bhi))
 return out
def score(g,target):
 if g is None:return None
 if sum(b for m,b,c in g)>target or sum(c for m,b,c in g)<target:return None
 def clamp(x,b,c): return min(c,max(b,x))
 if target==sum(c for m,b,c in g):
  x=[c for m,b,c in g];add=0
 else:
  l=min(b//m for m,b,c in g)-1;r=max((c+m-1)//m for m,b,c in g)+1
  while l+1<r:
   j=(l+r)//2
   if sum(clamp(j*m,b,c)for m,b,c in g)<=target:l=j
   else:r=j
  x=[clamp(l*m,b,c)for m,b,c in g]
  add=(target-sum(x))*((14*l+22)**2-(14*l+8)**2)
 def sq(m,x):
  j,r=divmod(x,m)
  return (m-r)*(14*j+8)**2+r*(14*j+22)**2
 return sum(sq(m,x0)for (m,b,c),x0 in zip(g,x))+add
def edge_test(a,b,E):
 M=58*C-59732+E
 T=52*M-735*C+6*H*L
 ep=(T-54*M+729*C)
 assert ep%4==0
 ep//=4
 G=[(True,k,n,(k-16)//2)for k,n in a]+[(False,k,n,(11-k)//2)for k,n in b]
 diagonal=sum(n*(26 if H else 25)*z*z for H,k,n,z in G)
 target2=diagonal-ep
 def row(H,k,n,z,T):
  size=(26-k if T else k) if H else (k if T else 25-k)
  pots=sorted(((z*Z,N-int(T==H and K==k))for S,K,N,Z in G if S==T and z*Z>0),reverse=True)
  ans=0
  for prod,q in pots:
   t=min(size,q);ans+=prod*t;size-=t
  return n*ans
 ub2=sum(row(H,k,n,z,True)+row(H,k,n,z,False) for H,k,n,z in G)
 return target2,ub2
def main():
 n=0; remain=[];ming=None
 A=list(counts(range(14,21,2),H,16,18)); B=list(counts(range(1,26,2),L,11,13))
 B.sort()
 for ea,a in A:
  for eb,b in B:
   z=zmax-7*(ea+eb)
   if z<0:break
   n+=1
   uh=(-z-122)//7;ul=(z-172)//7
   assert 7*uh==-z-122 and 7*ul==z-172 and (uh-H)%2==0 and (ul-L)%2==0
   x=score(make_intervals(a,b,True),(uh-H)//2)
   y=score(make_intervals(b,a,False),(ul-L)//2)
   if x is None or y is None:continue
   gap=x+y-882*z
   ming=gap if ming is None else min(ming,gap)
   if gap<=0:remain.append((a,b,gap,edge_test(a,b,ea+eb)))
 print(C,n,len(remain),ming)
 assert C!=1986 or (n==9534 and len(remain)==13 and all(req>cap for a,b,gap,(req,cap) in remain))
 for row in remain: print(row)
 if C==1986: print("mixed cut at most 1984")
if __name__=='__main__':main()
