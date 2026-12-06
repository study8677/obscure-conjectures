from fractions import Fraction as F
from math import comb,isqrt
from collections import Counter
from pathlib import Path
import json,sys
base=Path(__file__).resolve().parents[1]/'certificates'
n,d,h,H,a,b,c=306,47,49,128,4,42,51
z=F(b*c,n)
assert z.denominator==1; z=int(z)
D=lambda x:x*x+x-(b+c)*x+b*c-z
assert (z,D(d),D(h))==(7,20,28)
assert isqrt(D(d)*D(h))==23
assert 23+z+d+h-b-c==33
assert (D(h)+z, D(h)+z+2*h-b-c)==(35,40)
assert (D(d)+z,D(d)+z+2*d-b-c)==(27,28)
assert a*D(h)//(D(h)-23)==22
B0=(a+b+c)*(h*h+h)-(a*b+a*c+b*c)*h+a*b*c*(1-F(1,n))
assert F(h**3+3*h*h-B0,2)==924
assert h-22==27 and 27>16 and h-22+2==29
assert 1+29//2+29%2==16
res=[];cnt=Counter()
for k in range(23):
 for A in range(1,(51-k)//2+1):
  B=51-k-A
  if B>42:continue
  for common in range(1+min(A-1,B-1)):
   high=comb(A-1,2)+comb(B-1,2)+common
   T=924-k
   if not high<=T<=high+33*k:cnt['triangle']+=1;continue
   co=[(A-2,A-1-common),(A-1,common),(B-2,B-1-common),(B-1,common)]
   if sum(m*max(0,40-r-k) for r,m in co)+5*k>112:cnt['deficit']+=1;continue
   if sum(m*min(k,40-r) for r,m in co)<max(2*(T-high)-33*k,T-high-comb(k,2)):cnt['slots']+=1;continue
   res.append([A,B,common,k])
assert len(res)==15 and all(A in (1,2) and 28<=B<=34 for A,B,_,_ in res)
heavies={}
for J,Mmax in [(32,6),(33,4),(34,3)]:
 s=J+1
 assert [r for r in range(J+1) if r-F(r*r,s)<=4]==[0,1,2,3,4,*range(J-3,J+1)]
 r=J-3
 diag=s*(4-r)+r*r
 assert diag==16
 opts=[(o,e,s*e-s*o+r*r) for o in range(J-6,r+1) for e in (0,1) if abs(s*e-s*o+r*r)<=diag]
 assert opts==[(J-6,1,16)]
 # Adjacent minimal masks already share J-6 highs; their further common lows are limited.
 assert Mmax==2+28-(J-6)+(2 if J==32 else 1)
 needs=[(h-a)*D(h)-(J-1)*(J-14)-26*(51-J-p)-28*(p-1) for p in (1,2)]
 assert min(needs)>Mmax*(J-4)
 heavies[str(J)]={'max_heavy_lows':Mmax,'required_excess_lower_bound':int(min(needs))}
assert 5*28>128 and 4*31<128
out={'pure_local_mode_screen_counts':dict(sorted(cnt.items())),'intermediate_ordinary_modes':res,
     'large_clique_heavy_checks':heavies,'remaining_order_306_rows':0}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert out==json.loads((base/'certificate.json').read_text())
