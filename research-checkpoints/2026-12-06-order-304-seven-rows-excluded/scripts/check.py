from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import json,re,sys
from marked import evaluate
base=Path(__file__).resolve().parents[1]/'certificates'
R=[]
for line in (base/'rank-one-input.txt').read_text().splitlines():
    assert line.startswith('survivor 304 ') and line.endswith(': retain')
    n,d,h,a,b,c,u,v,w,H=map(int,re.findall(r'\d+',line))
    R.append((n,d,h,(a,b,c),(u,v,w),H))
assert len(R)==11
outputs=[];remaining=[]
for row in R:
    n,d,h,(a,b,c),mult,H=row
    if c-h==2:
        sink=StringIO()
        with redirect_stdout(sink):closed=evaluate(row)
        if closed:
            outputs.append({'row':row,'marked_witness':sink.getvalue()})
            continue
    if a!=1:
        remaining.append(row);continue
    z=F(b*c,n);assert z.denominator==1;z=int(z)
    S=(b-1)*(c-1)
    Dl,Dh=[x*x+x-(b+c)*x+b*c-z for x in (d,h)]
    W=isqrt(Dl*Dh)
    total=z*(H*Dh+(n-H)*W)
    sh=total-S*Dh+(Dh-W)*z*(n-H)
    sl=total-S*Dl+(Dh-W)*z*(n-H)
    assert 2*d<=b+c and d+h<=b+c
    cutoffs=(12,13) if h==36 else (14,14)
    out={}
    for label,start,last,slack in [('high_high',cutoffs[0],Dh-1,2*sh),('high_low',cutoffs[1],W,sh+sl)]:
        minima=[]
        for dot in range(start,last+1):
            delta=(2*Dh if label=='high_high' else Dh+Dl)-2*dot
            w=[isqrt(delta*x) for x in (Dh,Dl)]
            widths=[Dh+z,W+z]
            assert all(k<q for q,k in zip(widths,w))
            K=max(F(k,q-k) for q,k in zip(widths,w))
            margin=S*delta-K*slack
            assert margin>0
            minima.append([dot,str(margin)])
        out[label]=minima
    if h==36:
        assert Dh==24 and Dl==22 and H%2==1 and h%2==0
        assert F(Dh-2*Dl,2)<-z
    else:
        assert 2*(Dh-13)>Dh
        assert H*Dh>2*S
        m=h+((h-1)*(h-2)-(h-1)*(Dh+z+2*h-b-c)+Dh+z-1)//(Dh+z)
        assert m==74 and 3*m>H
    outputs.append({'row':row,'projector_margins':out})
assert len(outputs)==7 and len(remaining)==4
out={'excluded':outputs,'remaining':remaining}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert json.loads(json.dumps(out))==json.loads((base/'certificate.json').read_text())
