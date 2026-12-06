from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
import json,sys
base=Path(__file__).resolve().parent.parent/'certificates'

# Bound the residual complement population on one clique of twelve highs.
assert 27*(1+F(26,7))<12**2
for n in range(12,17):
    lower=2/max(F(1,a)+F(1,b) for a,b in product(range(1,7),repeat=2) if a+b>=n-4)
    assert lower>2+F(n,13)
assert 17-4>12 and 20-12+2==10
assert 576-3*26-16-14*26==118
assert 576-2*26-16-14*26==144
assert 11*8+6+2*7<118 and 11*8+6+8<118
assert 11*9+4*8+9<144 and 11*9+3*9+9<144 and 3*2*8+9<144

def multis(p):
    # All connected weighted-regular port multigraphs, up to harmless duplicate labelings.
    if p==2:return [(12,)]
    if p==3:return [(6,6,6)]
    return [(a,b,c,c,b,a) for a,b,c in product(range(13),repeat=3)
            if a+b+c==12 and sum(x>0 for x in (a,b,c))>=2]

def integer_gauge(p,weights):
    es=list(combinations(range(p),2)); den=p+sum(weights)
    out=set()
    for x in product(range(3),repeat=p):
        if min(x)!=0 or any(w and abs(x[i]-x[j])>1 for (i,j),w in zip(es,weights)):continue
        choices=[range(w+1) if x[i]==x[j] else (0,) for (i,j),w in zip(es,weights)]
        for t in product(*choices):
            gram=sum(a*a for a in x); balance=sum(x); deg=[0]*p
            for (i,j),w,hit in zip(es,weights,t):
                if x[i]==x[j]:
                    lo=-x[i]; hi=lo+1
                    gram+=(w-hit)*lo*lo+hit*hi*hi;balance-=(w-hit)*lo+hit*hi
                    deg[i]+=hit;deg[j]+=hit
                else:
                    v=-min(x[i],x[j]);gram+=w*v*v;balance-=w*v
                    deg[i if x[i]>x[j] else j]+=w
            if gram-F(balance*balance,den)<=3:
                assert max(x)<=1
                out.add((tuple(x),tuple(deg)))
    return out

spec={}
for p in range(2,5):
    union=set()
    for weights in multis(p):
        for x,r in integer_gauge(p,weights):
            h=sum(x)
            if p==2:
                if h==0:
                    assert r[0]==r[1] and r[0] in (0,1,2,3,4,10,11,12)
                else:assert all(ri==12*xi for ri,xi in zip(r,x))
            else:
                if h==0:
                    assert max(r)<=3 or (p==3 and all(ri==12 for ri in r))
                elif h==1:
                    assert all(ri==12 if xi else ri<=2 for ri,xi in zip(r,x))
                elif h==2:
                    assert all(ri in (11,12) if xi else ri<=1 for ri,xi in zip(r,x))
                    assert len({ri for ri,xi in zip(r,x) if xi})==1
                else:
                    assert p==4 and all(ri==12*xi for ri,xi in zip(r,x))
            union.add((x,r))
    spec[str(p)]={'labeled_port_weight_choices':len(multis(p)),'distinct_major_grade_and_hit_count_vectors':len(union)}

# Symmetric r=10 against another heavy low in K_{2,12}.
for r,overlaps in [(10,range(8,11)),(11,range(9,11)),(12,range(10,11))]:
    diag=14*(3-r)+r*r
    assert {(o,d) for o in overlaps for d in (0,1) if (14*d-14*o+10*r)**2<=2*diag}=={(r-2,1)}
assert 10**2>2*29 and (14-10)**2<=2*29

# One-high t optional ports versus an upper-pair middle with the same upper host.
for t in (0,1,2):
    d=28*(2-t)+(1-t)**2
    projected=28-3*(1-t)
    assert projected**2>d*9
assert 18-F(16**2,28)>3
R=json.loads((base/'roster-input.json').read_text())
S=[r for r in R['ordinary_modes'] if r[1]!=12]
T={k:[row for row in rows if not any(c[0]=='O' and 12 in c[1] for c in row)]for k,rows in R['rows'].items()}
T={k:len(v) for k,v in T.items() if v}
assert len(R['ordinary_modes'])==3 and sum(map(len,R['rows'].values()))==28
assert len(S)==2 and sum(T.values())==23 and len(T)==1
out={'gauge_checks':spec,'ordinary_modes':S,'abstract_counts':T}
print(json.dumps(out,sort_keys=True,indent=2))
if len(sys.argv)>1:assert out==json.loads((base/'certificate.json').read_text())
