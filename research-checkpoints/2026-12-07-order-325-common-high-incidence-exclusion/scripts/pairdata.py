from model import P,model
from fractions import Fraction as F
from itertools import permutations
from math import comb
from functools import lru_cache
@lru_cache(None)
def local(i,x,y):
 _,_,_,_,_,_,kind,a,b=P[i]
 if not x or not y:return ((F(0),0),)
 if kind=='cp':
  if x==y==1:return ((F(1),2*a),)
  if x!=y:return ((F(1,2),a),)
  return tuple((F(a+1-2*d,4),a-d)for d in range(a+1))
 if x*y<0:return ((F(-x*y,a+b),-x*y),)
 n=b if a==1 or x<0 else a
 s,t=abs(x),abs(y);o=a+b-n
 return tuple((F(k)-F(s*t,a+b),k*o)for k in range(max(0,s+t-n),min(s,t)+1))

@lru_cache(None)
def group(i,x,y):
 out={}
 for z in set(permutations(y)):
  q={F(0):0}
  for a,b in zip(x,z,strict=True):
   v={}
   for h0,k0 in q.items():
    for h,k in local(i,a,b):
     v[h+h0]=max(v.get(h+h0,-1),k+k0)
   q=v
  for dot,ovar in q.items():out[dot]=max(out.get(dot,-1),ovar)
 return tuple(out.items())

def pairdata(R,sh,t,u,ss,uu):
 q,s,_=t;v,z,_=u
 x=s[-1];y=z[-1]
 center=x*y/R
 cap=(3-q-x*x/R)*(3-v-y*y/R)
 best=-1;nonedge=False
 for A in ss:
  for B in uu:
   q={F(0):0}
   for (i,_),a,b in zip(sh,A,B,strict=True):
    vv={}
    for h0,k0 in q.items():
     for h,k in group(i,a,b):
      vv[h+h0]=max(vv.get(h+h0,-1),k+k0)
    q=vv
   best=max(best,max((o for z,o in q.items()if (1-z-center)**2<=cap),default=-1))
   nonedge=nonedge or any((z+center)**2<=cap for z in q)
 return best,nonedge

def high(i,x):
 *_,kind,a,b=P[i]
 if not x:return 0,0
 if kind=='cp':
  return (2*a,2*a*(a-1)) if x==1 else (a,comb(a,2))
 s=abs(x);opp=a if x<0 or a==1 else b
 return s*opp,s*comb(opp,2)+opp*comb(s,2)

def signature_stats(sh,sig):
 n=t=0
 for (i,_),row in zip(sh,sig,strict=True):
  for x in row:
   a,b=high(i,x);n+=a;t+=b
 return n,t

@lru_cache(None)
def group_range(i,x,y):
    out={}
    for z in set(permutations(y)):
        q={F(0):(0,0)}
        for a,b in zip(x,z,strict=True):
            v={}
            for h0,(lo,hi) in q.items():
                for h,k in local(i,a,b):
                    old=v.get(h+h0,(10**9,-1))
                    v[h+h0]=min(old[0],lo+k),max(old[1],hi+k)
            q=v
        for dot,(lo,hi) in q.items():
            old=out.get(dot,(10**9,-1))
            out[dot]=min(old[0],lo),max(old[1],hi)
    return tuple(out.items())

def range_all(R,sh,t,u,ss,uu):
    q,s,_=t;v,z,_=u
    x=s[-1];y=z[-1]
    center=x*y/R
    cap=(3-q-x*x/R)*(3-v-y*y/R)
    best=-1;least=10**9;edge=-1;nonedge=False
    for A in ss:
        for B in uu:
            q={F(0):(0,0)}
            for (i,_),a,b in zip(sh,A,B,strict=True):
                vv={}
                for h0,(lo,hi) in q.items():
                    for h,(k,l) in group_range(i,a,b):
                        old=vv.get(h+h0,(10**9,-1))
                        vv[h+h0]=min(old[0],lo+k),max(old[1],hi+l)
                q=vv
            for z,(lo,hi) in q.items():
                ed=(1-z-center)**2<=cap;ne=(z+center)**2<=cap
                if ed:edge=max(edge,hi)
                nonedge|=ne
                if ed or ne:best=max(best,hi);least=min(least,lo)
    return (edge,nonedge),(0,0) if best<0 else (least,best)
