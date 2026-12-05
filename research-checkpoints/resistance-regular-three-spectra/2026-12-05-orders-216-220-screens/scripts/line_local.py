import sys,json
from fractions import Fraction as F
from math import comb

def modes(row):
 n,lo,hi,(a,b,c),mult,nh=row
 assert c-hi==2
 z=F(b*c,n)
 D=lambda d:d*d+d-(b+c)*d+b*c-z
 dh,dl=D(hi),D(lo)
 edge=int(dh+2*hi-b-c+z)
 ne=int(dh+z)
 mid=hi+lo-b-c+z
 w=next(x for x in range(hi,-1,-1) if x<=mid or (x-mid)**2<=dh*dl)
 cost=dh+mid-w
 kmax=min(int(a*dh//cost),hi,n-nh) if cost>0 else min(hi,n-nh)
 cubic=(a+b+c)*(hi*hi+hi)-(a*b+a*c+b*c)*hi+a*b*c*(1-F(1,n))
 t0=F(hi**3+3*hi*hi-cubic,2)
 for k in range(kmax+1):
  T=t0-F((hi-lo)*k,2)
  if T.denominator!=1: continue
  m=hi-k
  e=T-k*w
  att=m<=ne and comb(m,2)>=e
  both=[]
  for s in range(1,(m+2)//2+1):
   l=m+2-s
   if l>edge+2 or comb(s-1,2)+comb(l-1,2)+s-1<e:continue
   if (s-1)*max(0,edge-k-(s-1))>a*dh-k*cost:continue
   if s==1 and T-comb(m,2)>m*max(0,edge-(l-2))+comb(k,2):continue
   both.append((s,l))
  e8=m<=28 and e<=m*m//4+2*m
  e7=m<=16 and e<=m*m//4+m
  yield k,m,int(e),att,both,e7,e8

pairs={(216,20,22),(216,28,31),(216,25,26)}
for ln in open(sys.argv[1]):
 row,status,*_=json.loads(ln)
 if status!='RETAIN' or tuple(row[:3]) not in pairs:continue
 print('row',row)
 M=list(modes(row))
 for x in M:print(*x)
 if row[:3]==[216,25,26]:
  assert all(not (att or both or e7) and m>=18 and m%2==0 for k,m,e,att,both,e7,e8 in M)
  print("Only even-degree exceptional E8 remains for even-sum census")
  continue
 if row[:3]==[216,28,31]:
  assert all(not (att or both or e8 or e7) for k,m,e,att,both,e7,e8 in M)
  print('EXCLUDED by vertex filters')
 else:
  assert [k for k,m,e,att,both,e7,e8 in M if e8]==[5,6]
  assert all(not (att or both or e7) for k,m,e,att,both,e7,e8 in M)
  print('E8 direction cases: 0 at k=5, 0 at k=6')
