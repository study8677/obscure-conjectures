"""Exact final component-budget verifier for the residual order-187 spectrum.

This script uses only 60 size/cost descriptors, overapproximating all
small ordinary bases after the analytic reductions in the proof.
No graph is reconstructed and no numerical optimization is used.
"""
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb
import json

budget=Q(5,8)
def T(x,y,extra_min=0,extra_max=0):
 l=17-x-y
 if l not in (1,3,5):return False
 h=comb(x-1,2)+comb(y-1,2)
 q=(123-l)//2
 return h+extra_min<=q<=h+extra_max+l*min(13,x+y-2)+comb(l,2)
@lru_cache(None)
def hist(n,max_d,p):
 out={}
 for seq in combinations_with_replacement(range(1+(p==0),max_d+1,2),n):
  out.setdefault(sum(seq),[]).append(tuple(sorted(Counter(seq).items())))
 return out
def bipartite():
 for n in range(12,17):
  for x in range(1,n//2+1):
   y=n-x
   for p in (0,1):
    L=hist(x,y,p);R=hist(y,x,p)
    for m in sorted(set(L)&set(R)):
     w=Q(x*y,n)-Q(m,16)
     if m<n-1 or not 0<w<=budget:continue
     for A in L[m]:
      for B in R[m]:
       if not all(a<=sum(v for b,v in B if T(a,b)) for a,_ in A):continue
       if not all(b<=sum(u for a,u in A if T(a,b)) for b,_ in B):continue
       yield m,w
def nonbipartite():
 for n in range(7,13):
  for p in (0,1):
   for seq in combinations_with_replacement(range(1+(p==0),n,2),n):
    ss=sum(seq);m=ss//2
    if ss%2 or not 4*n-10<=m<4*n:continue
    if any(sum(seq[-k:])>k*(k-1)+sum(min(d,k) for d in seq[:-k]) for k in range(1,n+1)):continue
    A=Counter(seq)
    if not all(x<=sum(v-int(x==y) for y,v in A.items() if T(x,y,max(0,x+y-n),min(x-1,y-1))) for x in A):continue
    # At least one half-integral low projection must have <=14 neighbors.
    for k in (range(n+1) if n<12 else (4,)):
     C=sorted((d for d in seq if d<=n-k),reverse=True)
     if len(C)>=k and m-sum(C[:k])<=14:
      yield m,Q(n,4)-Q(m,16)
      break
def reach(A,target,cap):
 R=[set() for _ in range(target+1)];R[0].add(Q(0))
 for k in range(target+1):
  for z in R[k]:
   for m,w in A:
    if k+m<=target and z+w<=cap:R[k+m].add(z+w)
 return R
if __name__=='__main__':
 A=sorted(set(bipartite())|set(nonbipartite()))
 assert len(A)==60
 assert all(m>0 and 0<w<=budget for m,w in A)
 B=reach(A,166,budget)
 C=reach(A,148,Q(1,4))
 assert not B[166] and not C[148]
 print(json.dumps({'descriptors':[[m,str(w)] for m,w in A],
                   'states_without_E7':sum(map(len,B)),
                   'states_with_E7':sum(map(len,C)),
                   'target_without_E7':sorted(map(str,B[166])),
                   'target_with_E7':sorted(map(str,C[148]))},indent=2))
