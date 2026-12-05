from fractions import Fraction as F
from math import comb
from itertools import combinations, product

# In E7 (the E8 subsystem orthogonal to one root), a marked root has
# 32 neighbors with product 1, paired by v -> u-v. E6 embeds in E7.
R=set()
for i,j in combinations(range(8),2):
 for a,b in product((-2,2),repeat=2):
  r=[0]*8; r[i]=a; r[j]=b; R.add(tuple(r))
R.update(v for v in product((-1,1),repeat=8) if v.count(-1)%2==0)
E7={v for v in R if v[0]+v[1]==0}
assert len(E7)==126
assert {sum(sum(x*y for x,y in zip(u,v))==4 for v in E7) for u in E7}=={32}
print("E6/E7 can supply at most 16 high neighbors, fewer than 20.")

d, cn_edge, cn_nonedge, cn_mixed = 30, 24, 22, 21
for k in (6,8,10):
 m=d-k; T=(684-k)//2
 if k<10: assert (m*m)//4+2*m<T-k*cn_mixed
 found=[]
 for a in range(1,(m+2)//2+1):
  b=m+2-a
  if b>cn_edge+2:continue
  r=0 if 2*a<14 else a-1
  E=comb(a-1,2)+comb(b-1,2)+r
  if E<T-k*cn_mixed:continue
  assert a<=4 and r==0
  found.append((a,b))
  for A in range((b-1)//2+1):
   if A and (b%2 or b>cn_nonedge+2):continue
   required=T-(E-A)
   if required>k*cn_mixed:continue
   if A:
    assert F(m+2-A,4)>3
    hi_cap=min(k, cn_nonedge-(b-2))
    label=f"pairs={A}"
   else:
    possible=[s for s in range(1,min(b,cn_mixed+1)+1) if s-F(s*s,b+1)<=3]
    large=[s for s in possible if s>3]
    hi_cap=0 if not large else min(k,(b-1)*(cn_edge-(b-2))//(min(large)-1))
    label="pure"
   upper=max(t*cn_mixed+(k-t)*(a+1)+comb(k-t,2) for t in range(hi_cap+1))
   assert upper<required
   print(k,a,b,label,"large cap",hi_cap,"triangle cap",upper,"required",required)
 assert found=={6:[(1,25),(2,24),(3,23),(4,22)],
                8:[(1,23),(2,22),(3,21),(4,20)],
                10:[(1,21),(2,20),(3,19),(4,18)]}[k]

# Marked attachment of host weight w: coordinate 1/2 requires
# (w+1−A)/4 ≤3; coordinate 1 makes a low common to the opposite pair.
for k in (6,8,10):
 m=d-k; w=m+2; T=(684-k)//2
 if m>cn_nonedge:
  print(k,"attachment rejected by high nonedge cap")
  continue
 good=[A for A in range(1,w//2+1) if F(w+1-A,4)<=3]
 through=cn_nonedge-m
 if not good:
  assert through<k
  print(k,"attachment has too few common lows")
  continue
 assert (k,w,good,through)==(10,22,[11],2)
 e=comb(m,2)-(good[0]-1)
 required=T-e
 for t in range(through+1):
  c=t*m+(k-t)*(m//2)
  l_cap=min(comb(k,2),comb(k-t,2)+t*(cn_mixed-m))
  assert c+l_cap<required
  print(k,"pure attachment",t,"mixed triangle cap",c+l_cap,"required",required)
print("For degree 30 the mixed-neighbor floor is 10, and equality requires an exceptional E8 component.")
