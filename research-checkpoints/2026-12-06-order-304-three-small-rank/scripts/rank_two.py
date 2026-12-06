from math import comb,gcd,isqrt
from pathlib import Path
import json,sys
cases={
 "81/84":(11808,194,69,93,2,43,-43,-49),
 "84/86":(5589,147,44,30,1,22,-30,-28)
}
out={}
for name,(S,N,q,p,m,o,L,B) in cases.items():
    minimum=(S*(N*q-S)+comb(N,2)-1)//comb(N,2)
    assert minimum>0
    bases=[];count=0
    for v in range(L,q):
        if (v+o)%m:continue
        D=q*q-v*v
        if D<minimum:continue
        r=D
        while gcd(r,S)>1:r//=gcd(r,S)
        if isqrt(r)**2!=r:continue
        bases.append([v,D])
        z=isqrt(q*p)
        for i in range(B,z+1):
            for j in range(B,z+1):
                if (i+o)%m or (j+o)%m:continue
                if q*(i*i+j*j)-2*v*i*j==p*D:count+=1
    assert count==0
    out[name]={"minimum_determinant":minimum,"bases":bases,"opposite_type_code_count":count}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:
    path=Path(__file__).resolve().parent.parent/'certificates/rank-two.json'
    assert out==json.loads(path.read_text())
