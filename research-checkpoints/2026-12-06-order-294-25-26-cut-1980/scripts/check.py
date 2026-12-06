from fractions import Fraction as F
from itertools import combinations_with_replacement
import json,sys
def system(t,s,hist):
 H16,H18=107-11*t,15-9*s
 A=[]
 for h,_ in hist:
  for r9 in range(10 if s else 1):
   for n in range(min(t,h-r9)+1):
    for rs in combinations_with_replacement(range(1,12),n):
     e=h-r9-sum(rs)
     if not 0<=e<=H16+H18:continue
     norm=sum((F(r)-F(r*r,12) for r in rs),F(r9)-F(r9*r9,10))+F(e,e+1)
     if norm>3:continue
     p11=sum(r*(r-1)for r in rs);p9=r9*(r9-1)
     um11=sum(r*(r-1+min(12,r-1+min(15,25-h)-4))for r in rs)
     um9=r9*(r9-1+min(12,r9-1+min(17,25-h)-4))
     A.append((h,sum(rs),r9,e,p11,p9,um11,um9))
 nb=len(hist)
 rows=[[int(x[0]==h)for x in A]for h,n in hist]+[[x[j]for x in A]for j in range(1,4)]
 rhs=[n for h,n in hist]+[176*t,162*s,16*H16+18*H18]
 for j,v in [(4,1100*t),(5,864*s),(6,-3102*t),(7,-2754*s)]:
  rows.append([x[j]*(1 if v>=0 else -1)for x in A]);rhs.append(v)
 return rows,rhs,nb+3,len(A)
ledger={}
for line in open(sys.argv[1]):
 k,y=json.loads(line)
 k=tuple(k)
 assert k not in ledger
 ledger[k]=y
for ii,hist in enumerate([[(11,127),(13,45)],[(9,1),(11,125),(13,46)]]):
 for t,s in [(6,0),(7,0),(8,0),(9,0),(9,1)]:
  A,b,E,N=system(t,s,hist)
  y=ledger.pop((ii,t,s))
  assert len({j for j,v in y})==len(y)
  assert all(type(j) is int and type(v) is int and 0<=j<len(b) and (j<E or v>=0)for j,v in y)
  c=sum(b[j]*v for j,v in y)
  assert c<0 and all(sum(A[j][k]*v for j,v in y)>=0 for k in range(N))
  print(f'low histogram {ii}, 11-cliques {t}, 9-cliques {s}: {N} profiles, exact RHS {c}')
assert not ledger
assert 16*107+18*15==14+16*105+18*16==1982
assert 107+15==1+105+16==122
print('profiles 0 and 8 share the same low histograms, and the same exceptional population and total incidences after removing cliques')
print('all three cut-1982 histograms excluded; mixed cut at most 1980')
