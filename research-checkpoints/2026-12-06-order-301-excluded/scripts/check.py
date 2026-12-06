from math import isqrt
from pathlib import Path
import json,sys
base=Path(__file__).resolve().parents[1]/'certificates'
n,H=301,147
L=n-H
a,b,c=1,35,43
lo,hi=38,40
m=(4,125,171)
assert sum(m)==n-1
assert sum(t*x for t,x in zip(m,(a,b,c)))==L*lo+H*hi
assert sum(t*x*x for t,x in zip(m,(a,b,c)))==L*lo*(lo+1)+H*hi*(hi+1)
z=b*c//n; S=(b-a)*(c-a)
assert z*n==b*c and z==5 and S==1428
D=lambda x:x*x+x-(b+c)*x+b*c-z
assert (D(lo),D(hi))==(18,20)
assert isqrt(D(lo)*D(hi))==18
U=H*5*20+L*5*18
bound_hi=U-S*D(hi)+2*z*L
bound_lo=U-S*D(lo)+2*z*L
assert (bound_hi,bound_lo)==(1540,4396)
screen={}
for label,cap,lim in [('high_high',2*bound_hi,10),('high_low',bound_hi+bound_lo,9)]:
    margins=[]
    for g in range(1,lim+1):
        w=isqrt(2*g*D(hi))
        assert w<23
        diff=2*S*g*(23-w)-cap*w
        assert diff>0
        margins.append([g,w,diff])
    screen[label]=margins
assert 2*(20-9)>20 and (hi-a)*20==39*20 and H%2==1 and (hi-1)%2==1
assert (base/'spectrum.txt').read_text().splitlines()==[
  'survivor 301 38 40 integer (1, 35, 43) (4, 125, 171) 147',
  'order 301 necessary-spectra survivors 1']
out={'candidate':{'order':n,'degrees':[lo,hi],'high_count':H,'roots':[a,b,c],'multiplicities':m},
     'positive_contradiction_margins':screen,'identical_high_class_internal_degree':39,'remaining_rows':0}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert json.loads(json.dumps(out))==json.loads((base/'certificate.json').read_text())
