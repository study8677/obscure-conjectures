from itertools import combinations_with_replacement
from math import comb
from model import model, P
from pairdata import signature_stats,high
from bitrange import bit_range,combined
from dot_ranges import dot_range
from pathlib import Path
from fractions import Fraction as F
import json

def problem(c):
 A,r,d,T,sg,sh,R=model(c)
 N0=len(T)
 sizes=[];hh=[]
 for z in sg:
  pairs=[signature_stats(sh,sig)for sig in z]
  k={i for i,j in pairs}
  assert len(k)==1
  sizes.append(k.pop());hh.append(max(j for i,j in pairs))
 table={};glob={};detail={};overlap=[-1]*N0
 for i,j in combinations_with_replacement(range(N0),2):
  z=detail[i,j]=bit_range(R,sh,T[i],T[j],sg[i],sg[j])
  v=(-1 if z[1] is None else z[1][1],z[0] is not None)
  q=[x for x in z if x is not None]
  glob[i,j]=(min((x[0] for x in q),default=0),max((x[1] for x in q),default=0))
  table[i,j]=v
  overlap[i]=max(overlap[i],v[0]);overlap[j]=max(overlap[j],v[0])
 I=[i for i in range(N0)if sizes[i]<=36 and hh[i]+(36-sizes[i])*overlap[i]+comb(36-sizes[i],2)>=(684+sizes[i])//2]
 key=','.join(map(str,c))
 for pair,cert in json.loads((Path(__file__).resolve().parents[1]/'certificates'/'filtered-dots.json').read_text()).get(key,{}).items():
  i,j=(I[k]for k in map(int,pair.split(',')))
  om=dot_range(R,sh,T[i],T[j],sg[i],sg[j])
  gone={F(a,b)for a,b,n in cert}
  z=tuple((min(x[0]for x in ss),max(x[1]for x in ss))if ss else None for bit in (0,1)
          for ss in [[r for (v,w),r in om.items() if w==bit and v not in gone]])
  detail[i,j]=z
  table[i,j]=(-1 if z[1] is None else z[1][1],z[0] is not None)
  q=[x for x in z if x is not None]
  glob[i,j]=(min((x[0] for x in q),default=0),max((x[1] for x in q),default=0))
 A=[A[i]for i in I];N=len(I)
 bd={(i,j):table[I[i],I[j]]for i,j in combinations_with_replacement(range(N),2)}
 bad={e for e,(m,b) in bd.items()if m<0 and not b}
 yes=[{j for j in range(N)if bd[min(i,j),max(i,j)][0]>=0}for i in range(N)]
 forced=[{j for j in yes[i]if not bd[min(i,j),max(i,j)][1]}for i in range(N)]
 weights=[]
 for i,old in enumerate(I):
  deg=36-sizes[old]
  need=(684+sizes[old])//2-hh[old]-comb(deg,2)
  w=[max(0,bd[min(i,j),max(i,j)][0])for j in range(N)]
  tests=[]
  for t in sorted(set(w)|{0}):
   Z=[max(0,x-t)for x in w]
   thresh=need-deg*t+Z[i]
   if thresh>0:tests.append((Z,thresh))
  demands=set()
  for sig in sg[old]:
   dh=0
   for (m,_),row in zip(sh,sig,strict=True):
    kind,a,b=P[m][6:]
    hhdeg=2*a-2 if kind=='cp' else a+b-2
    dh+=sum(high(m,x)[0]*(37-hhdeg) for x in row)
   demands.add(dh)
  low=[glob[min(old,x),max(old,x)][0]for x in I]
  highc=[glob[min(old,x),max(old,x)][1]for x in I]
  tests.append((highc,min(demands)-sizes[old]+highc[i]))
  tests.append(([-a for a in low],-max(demands)+sizes[old]-low[i]))
  z=[detail[min(old,j),max(old,j)] for j in I]
  tests.extend(combined(z,deg,need,min(demands)-sizes[old],max(demands)-sizes[old],i))
  weights.append(sorted({(tuple(a),b) for a,b in tests}))
 return A,r,d,bad,yes,forced,[sizes[i]for i in I],N0,weights

def rows(B,r,lo,up,yes,forced,K,weights):
 I=[i for i in range(len(B)) if up[i]>0]
 L=[({i},1,lo[i])for i in I if lo[i]]+[({i},-1,-up[i])for i in I if up[i]<241]
 for i in I:
  if lo[i]>=1:
   L.extend(((yes[i],1,36-K[i]+int(i in yes[i])),(forced[i],-1,-36+K[i]-int(i in forced[i]))))
 extra=[(z,m)for j in I if lo[j]>=1 for z,m in weights[j]]
 return I,[(*B[i],*(a*int(i in s)for s,a,_ in L),*(z[i]for z,_ in extra))for i in I],(*r,*(x for _,_,x in L),*(m for _,m in extra))
