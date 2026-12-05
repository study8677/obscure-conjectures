"""Exact population sweep for the three rank-two relaxed tail models."""
from certify_frames import *
from sympy import Matrix
from fractions import Fraction
from itertools import product
c='192_20_22_2';r,n,d,e,x,y,z,lo,hi,S,F,mh=CASES[c]
off=F*y*z//n
def cases():
 b=-1
 Gf=open('GRAM_'+c+'.in').read().splitlines()
 for a in map(json.loads,open('TAIL_'+c+'.jsonl')):
  if not isinstance(a,list):continue
  if a[0]=='BASIS':b=a[1]
  if a[0]=='OPEN':yield b,data(c,Gf[b]),a[1]
def dotrange(base,state,counts):
 G,D,V,W=base
 adj=[[G[1][1],-G[0][1]],[-G[1][0],G[0][0]]]
 V=[V[j] for j in state];W=[W[j] for j in state]
 dirs=[p for p in product(range(-2,3),repeat=2) if p>(0,0)]
 Vz=[[ip(v,p) for v in V] for p in dirs]
 for i,(m,v,w) in enumerate(zip(counts,V,W)):
  if m==0:continue
  degree=(d,e)[w];lo=[];hi=[]
  for j,(b,u,t) in enumerate(zip(counts,V,W)):
   a=ip([ip(v,row) for row in adj],u)
   if a%D:return False
   dot=a//D
   A=dot+off+(degree+(d,e)[t]-y-z)*F
   if dot+off<0:lo.append(b-(i==j))
   else:lo.append(0)
   if A>=0 and A<=F*(min(degree,(d,e)[t])-1):hi.append(b-(i==j))
   else:hi.append(0)
  if any(x>y for x,y in zip(lo,hi)):return False
  rest=degree-sum(lo);sp=[y-x for x,y in zip(lo,hi)]
  if rest<0 or rest>sum(sp):return False
  for p,t in zip(dirs,Vz):
   desire=(degree-x)*ip(v,p)-ip(lo,t)
   for sign in (-1,1):
    h=rest;bound=0
    for zz,cap in sorted(zip(t,sp),key=lambda v:sign*v[0],reverse=True):
     q=min(h,cap);bound+=q*zz;h-=q
     if not h:break
    if sign*(desire-bound)>0:return False
 return True
def check(base,state):
 E,U,N=constraints(c,base,(),state)
 R,j=Matrix([[v.get(i,0) for i in range(N)]+[s] for v,s in E]).rref()
 J=[i for i in range(N) if i not in j]
 cc=[]
 for a in range(len(j)):
  row=R.row(a);D=lcm(*(t.q for t in row));cc.append((int(D*row[N]),[int(D*row[t]) for t in J],int(D)))
 cnt=Counter()
 W=[base[3][i] for i in state]
 for u in product(*(range((lo,hi)[W[i]]+1) for i in J)):
  out=[0]*N
  for i,f in zip(J,u):out[i]=f
  for i,(x0,q,d0) in zip(j,cc):
   t=x0-ip(q,u)
   if t<0 or t%d0:break
   out[i]=t//d0
  else:
   for i in range(r):out[i]+=mh if W[i] else 1
   cnt['population']+=1
   if dotrange(base,state,out):cnt['range']+=1
 assert not cnt['range'],cnt
 return cnt['population']

if __name__=='__main__':
 for b,base,state in cases():print(b,check(base,state))
