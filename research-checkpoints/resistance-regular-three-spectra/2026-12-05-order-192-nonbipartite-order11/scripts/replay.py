from itertools import combinations,combinations_with_replacement,product
from collections import Counter
from fractions import Fraction as F
from sys import argv
from pathlib import Path
import json

def cycle(vs):
 return {tuple(sorted((a,b))) for a,b in zip(vs,vs[1:]+vs[:1])}
def partitions(n,a=3):
 yield ()
 for k in range(a,n+1):
  for r in partitions(n-k,k):yield (k,*r)
n=11
K=set(combinations(range(n),2))
def pairs_for(st):
 if not st:yield [];return
 a,*u=st
 for b in u:
  for t in pairs_for([x for x in u if x!=b]):yield [(a,b),*t]
def assigns(n,k):
 if not k:yield ();return
 for i in range(n+1):
  for z in assigns(n-i,k-1):yield (i,*z)
def bases():
 keys=list(combinations(range(5,11),2))
 for m in range(1<<len(keys)):
  E={ab for i,ab in enumerate(keys) if m>>i&1}
  d=Counter(x for e in E for x in e)
  if all(x in (0,2,4) for x in d.values()) and not any(d[a]==d[b]==2 for a,b in E):
   yield ('deg4',m),{e for e in K if e[0]<4}|E
 for x in range(6):
  S=[t for k in range(3) for t in combinations(range(x),k)]
  for y in range(n-x+1):
   for T in combinations_with_replacement(S,y):
    d=Counter(i for t in T for i in t)
    if any(d[i]!=5-x for i in range(x)):continue
    R0=set(combinations(range(x),2)) | {(j,i+x) for i,t in enumerate(T) for j in t}
    ends=[i+x for i,t in enumerate(T) if len(t)==1]
    pool=[i+x for i,t in enumerate(T) if len(t)==0]
    for ps in pairs_for(ends):
     for counts in assigns(len(pool),len(ps)):
      R=set(R0);j=0
      for (u,v),m in zip(ps,counts):
       path=[u,*pool[j:j+m],v];j+=m
       R.update(tuple(sorted((a,b))) for a,b in zip(path,path[1:]))
      for cy in partitions(len(pool)-j):
       if sum(cy)!=len(pool)-j:continue
       A=set(R);l=j
       for c in cy:
        A|=cycle(pool[l:l+c]);l+=c
       yield ('deg6+',x,y,T,ps,counts,cy),K-A
def cand(E):
 H=[]
 for mask in range(1<<n):
  P=n-mask.bit_count()
  if (15-2*P)**2>21:continue
  if any(mask>>i&1 and mask>>j&1 for i,j in E):continue
  if sum(not(mask>>i&1 or mask>>j&1) for i,j in E)>20:continue
  H.append((mask,P))
 return H
def comp(a,b):
 x,p=a;y,q=b
 if abs(15-2*p)!=abs(15-2*q):return False
 return 11-2*(x^y).bit_count()+(1 if p==q else -1) in (0,4)
def subsets(H):
 def go(J,b):
  if len(J)>0 and len(J)%2==0:yield J
  for k in b:
   yield from go(J+[k],[v for v in b if v>k and comp(H[k],H[v])])
 yield from go([],list(range(len(H))))
def calc():
 total=Counter()
 for tag,E in bases():
  total['bases']+=1
  H=cand(E)
  for ks in subsets(H):
   total['sets']+=1
   hh=[H[k][0] for k in ks];T=len(hh)
   diag=[14-T+4*sum(m>>i&1 for m in hh) for i in range(n)]
   if min(diag)<0:continue
   fixed=[];free=[]
   for i,j in sorted(K):
    edge=(i,j) in E
    a=4*edge-2+sum((1 if m>>i&1 else -1)*(1 if m>>j&1 else -1) for m in hh)
    fixed.append((i,j,a))
    if not edge and all(not (m>>i&1 and m>>j&1) for m in hh):free.append((i,j,a))
   ff={(i,j)for i,j,a in free}
   upper=sum(x*x for x in diag)+2*sum(max(a*a,(a+8)**2)if (i,j) in ff else a*a for i,j,a in fixed)
   if sum(diag)**2>5*upper:continue
   raise AssertionError((tag,hh,len(free),diag))

 assert total=={'bases':1330,'sets':3100}
 return dict(total)
if __name__=='__main__':
 d=calc()
 if argv[1:]==['--emit']: print(json.dumps(d,separators=(',',':')))
 else:
  assert d==json.loads((Path(__file__).parent.parent/'certificates/rank.json').read_text())
  print('1,330 represented bases and 3,100 necessary half-projection sets; all excluded.')
