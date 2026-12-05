from fractions import Fraction as F
from math import comb
rows={}
for k in (11,13):
 m=24-k; bound=27-2*k; options=[]
 for a in range(1,(m+2)//2+1):
  b=m+2-a
  small_deficit=(a-1)*max(0,18-k-(a-2))
  if small_deficit<=bound:options.append((a,b))
 rows[k]=options
 print(k,"deficit slack",bound,"possible base-edge weights",options)
assert rows=={11:[(1,14)],13:[(1,12)]}
# Every ordinary edge remaining has a weight-one leaf and even host.
assert not any(b%2 for pairs in rows.values() for a,b in pairs)
k=11;T=197;b=14
e=comb(13,2)
assert T-e==119
rs=[r for r in range(1,b+1) if r-F(r*r,b+1)<=3]
assert rs==[1,2,3,4,11,12,13,14]
cmax=(b-1)*(18-(b-2))
possible=[]
for t in range(k+1):
 if t*10>cmax:continue
 if t*15+(k-t)*3+comb(k-t,2)>=T-e:possible.append(t)
assert possible==[7]
lmax=7*(15-10)+comb(4,2)
assert cmax+lmax==T-e and (cmax,lmax)==(78,41)
r=11; res=3-(r-F(r*r,b+1))
ok=[overlap for overlap in range(2*r-b,r+1) if abs(overlap-F(r*r,b+1))<=res]
assert ok==[8]
assert 7*(b-r)>b
print("K14 impossible:",cmax,lmax,"7 large masks","star overlap",ok[0],
      "disjoint omissions",7*(b-r),">",b)
print("Every generalized-line high component would be K12.")
