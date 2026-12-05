from math import comb
from pathlib import Path
from sys import argv
import json
def exact():
    def high(a,b): return comb(a-1,2)+comb(b-1,2)+min(a,b)-1
    def mixed(a,b,C):return (C-a)*(a-1)+(C-b)*(b-1)+2*(2*C-a-b)
    t22=[]
    for l in (4,6,8,10):
        for a in range(2,13):
            b=24-l-a
            if 2<=b<=a:
                z=high(a,b)+mixed(a,b,12)+comb(l,2)
                if z>=138-l//2:t22.append([l,a,b,z])
    assert min(v[0] for v in t22)==6 and max(v[1] for v in t22)==11 and min(v[2] for v in t22)==3
    for n in (11,12):
        h=max(high(a,b) for a in range(1,n) for b in range(1,n) if a+b==20)
        assert h==81 and h+4*12+6<136
        P=max(p for p in range(n+1) if (2*p-n-4)**2 <= (32-n)*(12-n))
        assert P=={11:9,12:8}[n]
    t30=[]
    for l in range(0,13,2):
        upper=max(high(a,b)+mixed(a,b,16)+comb(l,2) for a in range(4,17)
                  for b in range(4,17) if a+b==32-l)
        assert upper < 302-l//2
        t30.append(upper)
    assert high(11,11)+10*12+comb(10,2)<297
    assert high(11,9)+12*12+comb(12,2)<296
    small30=max(high(a,b) for a in range(1,12) for b in range(1,12) if a+b==20)
    assert small30==81
    assert small30+12*12+comb(12,2)<296
    bip22=[]
    for l in (4,6,8,10):
        for a in range(1,17):
            b=24-l-a
            if not 1<=b<=a:continue
            z=(comb(a-1,2)+comb(b-1,2)+comb(l,2)+(a-1)*min(l,16-a)+(b-1)*min(l,16-b))
            if z>=138-l//2:bip22.append([l,a,b,z])
    assert max(q[1] for q in bip22)==14
    return dict(ordinary_nonbip22=t22,ordinary_bip22=bip22,nonbip30_maxima_to12=t30)
if __name__=='__main__':
    d=exact()
    if argv[1:]==['--emit']:print(json.dumps(d,separators=(',',':')))
    else:
        assert d==json.loads((Path(__file__).parent.parent/'certificates/degree-tables.json').read_text())
        print('Exact ordinary-base degree and triangle tables replayed.')
