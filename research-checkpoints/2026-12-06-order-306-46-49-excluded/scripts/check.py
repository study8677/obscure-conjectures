from math import comb
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
import json,sys
base=Path(__file__).resolve().parents[1]/'certificates'
n,d,h,H,a,b,c=306,46,49,186,3,42,51
z=F(b*c,n);assert z==7
D=lambda x:x*x+x-(b+c)*x+b*c-z
assert (D(d),D(h))==(19,28)
E,N=40,35
W=max(j for j in range(d) if (j+(b+c-d-h)-z)**2<=D(d)*D(h))
assert W==32 and int(a*D(h)/(D(h)+d+h-b-c+z-W))==16
T0=938
out={}
for k in range(0,14,2):
 T=T0-F((h-d)*k,2);assert T.denominator==1
 m=h-k; assert m>35 and m>16
 cnt=Counter()
 for A in range(1,(m+2)//2+1):
  B=m+2-A
  if B>42:cnt['weight']+=1;continue
  U=comb(A-1,2)+comb(B-1,2)+A-1
  if U<T-k*W:cnt['high_triangle']+=1;continue
  if (A-1)*max(0,E-k-(A-1))>a*D(h)-5*k:cnt['small_side_deficit']+=1;continue
  budget=0
  for J in (A,B):
   pure=J>N+2
   ch=max(0,J-(2 if pure else 3))
   s=(J-1)*min(k,E-ch)
   if pure:
    r=max(r for r in range(1,min(J,d,W+1)+1) if F(r)-F(r*r,J+1)<=c-d)
    s=min(s,k*(r-1))
   budget+=s
  assert U+min(budget+comb(k,2),(budget+k*W)//2,k*W)<T,(k,A,B)
  cnt['mixed_triangle']+=1
 assert sum(cnt.values())==(m+2)//2
 out[str(k)]=dict(sorted(cnt.items()))
assert (c-b)==9 and h-16+2==35 and h-14+2==37
assert (35+1)//2==18 and 5*37<186 and 18-5>9
certificate={'excluded_local_mixed_degrees':out,'remaining_mixed_degrees':[14,16],'large_hosts_needed':6,'available_positive_directions':5}
print(json.dumps(certificate,sort_keys=True,indent=2))
if len(sys.argv)>1:assert certificate==json.loads((base/'certificate.json').read_text())
