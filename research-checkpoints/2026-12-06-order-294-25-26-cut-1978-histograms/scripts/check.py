from math import comb
from itertools import combinations_with_replacement
import cut_screen as base
import json,sys
def matrix(a,b):
 C=base.C
 E=sum(n*(k-16)*(k-18)for k,n in a)+sum(n*(h-11)*(h-13)for h,n in b)
 M=58*C-59732+E
 T=52*M-735*C+6*122*172
 e4=T-54*M+729*C; assert e4%4==0
 z7=376156-189*C-7*E
 G=[(1,k,n,(k-16)//2)for k,n in a]+[(0,k,n,(11-k)//2)for k,n in b]
 p=len(G); pairs=list(combinations_with_replacement(range(p),2)); J=len(pairs); W=J+p
 def row(dic):
  v=[0]*W
  for i,x in dic.items():v[i]=x
  return v
 def inc(pair,i):
  return int(pair[0]==i)+int(pair[1]==i)
 def opp(pair,i):
  return pair[1] if pair[0]==i else pair[0]
 rows=[];rhs=[]
 def add(v,s):rows.append(v);rhs.append(s)
 for i,(H,k,n,z) in enumerate(G):
  for targ in (0,1):
   d=(26-k if targ else k)if H else (k if targ else 25-k)
   add(row({j:inc(pair,i)for j,pair in enumerate(pairs)if inc(pair,i) and G[opp(pair,i)][0]==targ}),n*d)
 edge2=sum(n*(25+H)*z*z for H,k,n,z in G)-e4//4
 assert edge2%2==0
 add(row({j:G[i][3]*G[k][3]for j,(i,k)in enumerate(pairs)}),edge2//2)
 eq=len(rows)
 for j,(i,k)in enumerate(pairs):
  n=G[i][2];m=G[k][2]
  add(row({j:1}),comb(n,2)if i==k else n*m)
 ranges=base.make_intervals(a,b,True)+base.make_intervals(b,a,False)
 for i,(H,k,m,z)in enumerate(G):
  check,lo,hi=ranges[i]
  assert check==m
  coef={j:inc(pair,i)*G[opp(pair,i)][1]*(1-2*G[opp(pair,i)][0]) for j,pair in enumerate(pairs)if inc(pair,i)}
  bias=m*(49-5*k if H else -35+6*k)
  for l in range(lo//m,hi//m+1):
   d=(14*l+22)**2-(14*l+8)**2
   v={j:val*d for j,val in coef.items()};v[J+i]=-2
   add(row(v),-2*m*(14*l+8)**2-(bias-m-2*m*l)*d)
 add(row({J+i:1 for i in range(p)}),882*z7)
 return rows,rhs,eq,2*p,J,p
from pathlib import Path
import gzip
N,profiles=base.main()
assert N==5209681 and len(profiles)==41809
ledger={}
pieces=sorted(Path(sys.argv[2]).glob("dual-*.gzpart"))
for line in gzip.decompress(b"".join(p.read_bytes()for p in pieces)).splitlines():
 i,y=json.loads(line)
 assert i not in ledger
 ledger[i]=y
residual=[]
margin=None
for i,(a,b,gap,edge) in enumerate(profiles):
 if i not in ledger:
  residual.append((i,a,b))
  continue
 A,rhs,E,_,J,p=matrix(a,b)
 y=ledger.pop(i)
 assert len({j for j,v in y})==len(y)
 assert all(type(j) is int and type(v) is int and 0<=j<len(rhs) and (j<E or v>=0)for j,v in y)
 c=sum(rhs[j]*v for j,v in y)
 assert c<0 and all(sum(A[j][k]*v for j,v in y)>=0 for k in range(J+p))
 margin=-c if margin is None else min(margin,-c)
assert not ledger and len(residual)==981
print(f'lattice and third-moment screen: {len(profiles)} profiles of {N}')
print(f'exact separating forms: {len(profiles)-len(residual)}; positive minimum margin {margin}')
for r in residual:print(r)
