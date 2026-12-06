from model import build,optimum
from rank_two import model
from ast import literal_eval
from pathlib import Path
import json
def dot(a,b):return sum(x*y for x,y in zip(a,b))
p=Path(__file__).resolve().parents[1]/'certificates'
bases=json.loads((p/'bases.json').read_text())
local=json.loads((p/'neighborhoods.json').read_text())
target={(324,40,46): (324,40,46,3,36,48,2,146,175,117),
        (324,43,46): (324,43,46,6,36,48,2,101,220,92),
        (324,49,52): (324,49,52,6,42,54,2,106,215,66),
        (324,85,88): (324,85,88,12,72,90,2,33,288,260),
        (325,60,62): (325,60,62,5,53,65,2,102,220,108),
        (325,72,75): (325,72,75,5,65,78,2,70,252,272)}
ub=set();un=set();special=0
for t in sorted(target.values()):
    x=y=z=0
    for m in model(*t):
        P,S,E,e,L,H,_=m
        k=str((t,P))
        if k in bases:
            u=bases[k];ub.add(k)
            assert len(u)==len(e) and all(type(v)is int for v in u)
            coeff=[sum(v*row[j] for v,row in zip(u,E)) for j in range(len(S))]
            assert sum(q*(l if q>=0 else h) for q,l,h in zip(coeff,L,H))>dot(u,e)
            x+=1;continue
        for edge in (0,1):
            problem=build(t,m,edge)
            if problem is None: continue
            k=str((t,P,edge))
            if k not in local:
                assert (t[:3],P,edge)==((324,85,88),-5832,0)
                c=5832**2
                assert all((a-c*b)%(3*c)==0 for a,b in zip(E[4],E[1]))
                assert (e[4]-c*e[1])%(3*c)!=0
                special+=1;z+=1
            else:
                u,v=local[k];un.add(k)
                assert len(u)==len(problem[1]) and len(v)==len(problem[3])
                assert all(type(x)is int for x in u+v) and min(v)>=0
                assert optimum(problem,u,v)>0
                y+=1
    assert x+y+z>0
    print(t,'old bases',x,'new edge states',y,'integrality',z)
assert special==1 and ub==set(bases) and un==set(local)
print('all six remaining rank-two spectra excluded (four at 324, two at 325)')
