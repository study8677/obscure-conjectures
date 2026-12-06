from fractions import Fraction as F
from math import comb
from collections import defaultdict
d,h=37,38;W=23;E=28
def options(A,B,t):
 U,V=A-1,B-1
 if not t:
  for r in range(U+1):
   for s in range(V+1):
    if r+s<=W and r-F(r*r,A)+s-F(s*s,B)+(1-F(r,A)-F(s,B))**2/(F(1,A)+F(1,B))<=3:
     yield r,s
  return
 for x in (F(0),F(1,2),F(1)):
  for rv,sv in ([(0,t)] if x==0 else [(t,0)] if x==1 else [(u,u) for u in range(t+1)]):
   p=x*x+(1-x)**2+rv*(1-x)**2+(t-rv)*x*x
   if p>3:continue
   for r in range(U-t+1):
    q=p+r*(1-x)**2+(U-t-r)*x*x
    if q>3:continue
    for s in range(V-t+1):
     if r+s+rv+sv<=W and q+s*x*x+(V-t-s)*(1-x)**2<=3:yield r+rv,s+sv
D=set()
for k in range(0,25,2):
 T=481-k//2
 m=h-k
 for A in range(1,(m+2)//2+1):
   B=m+2-A
   if B>30:continue
   U,V=A-1,B-1
   if comb(U,2)+comb(V,2)+U+k*W<T:continue
   if U*max(0,E-k-U)>102-4*k:continue
   D.add((k,A,B))
while 1:
 possible=defaultdict(set)
 for k,A,B in D:possible[A].add(B);possible[B].add(A)
 keep={}; patterns={}
 for k,A,B in D:
   T=481-k//2;budget=102-4*k;m=h-k;U,V=A-1,B-1
   for t in range(1+(min(U,V) if possible[A]&possible[B] else 0)):
     e=comb(U,2)+comb(V,2)+t
     Cmin=max(T-e-comb(k,2),2*(T-e)-W*k)
     R=(U-t)*min(k,E-(A-2))+t*min(k,E-(A-1))
     S=(V-t)*min(k,E-(B-2))+t*min(k,E-(B-1))
     if min(k*W,R+S)<Cmin:continue
     if k:
       opts={(r,s) for r,s in options(A,B,t) if W-min(W,r+s+min(k-1,d-(1+r+s)))<=budget}
       if not opts:continue
       mx=min(k*max(r+s for r,s in opts),min(R,k*max(r for r,s in opts))+min(S,k*max(s for r,s in opts)))
       if mx<Cmin:continue
     else:opts={(0,0)}
     # Exact bitset DP over (first host total, second host total) by deficit.
     stride=S+1
     states=[0]*(budget+1)
     states[0]=1
     choices=[]
     for r,u in opts:
      loss=max(0,W-r-u-min(k-1,d-(1+r+u)))
      if r<=R and u<=S and loss<=budget:
       mask=sum(((1<<(S+1-u))-1)<<(i*stride) for i in range(R+1-r))
       choices.append((r*stride+u,loss,mask))
     for _ in range(k):
      nxt=[0]*(budget+1)
      for shift,loss,mask in choices:
       for j in range(budget+1-loss):
        nxt[j+loss]|=(states[j]&mask)<<shift
      states=nxt
     feasible=False
     for loss,bits in enumerate(states):
      if not bits:continue
      need=max(Cmin,E*m-2*e+loss-budget)
      mask=0
      for r in range(R+1):
       s0=max(0,need-r)
       if s0<=S:mask|=((1<<(S+1-s0))-1)<<(r*stride+s0)
      if bits&mask:feasible=True;break
     if not feasible:continue
     keep.setdefault((k,A,B),[]).append(t)
     patterns[k,A,B,t]=(Cmin,R,S,opts)
 if set(keep)==D:break
 D=set(keep)
assert (len(keep),sum(map(len,keep.values())))==(20,30)
print('ordinary modes',len(keep),sum(map(len,keep.values())))
print(sorted(keep.items()))
assert all((A<=4 and B>=12 and t==[0]) or (5<=A<=B<=11 and min(t)>=4) for (_,A,B),t in keep.items())
