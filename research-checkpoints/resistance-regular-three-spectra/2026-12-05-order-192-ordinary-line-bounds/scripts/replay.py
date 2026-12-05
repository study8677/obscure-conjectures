from math import comb
from pathlib import Path
from sys import argv
import json
def make():
    def upper(l,a,b,c,g):
        return (comb(a-1,2)+comb(b-1,2)+g+comb(l,2)+
                (a-1)*min(l,c-a)+(b-1)*min(l,c-b))
    bip22=[]
    for a in range(1,17):
        b=22-a
        if 1<=b<=a and upper(2,a,b,16,0)>=137:bip22.append([a,b])
    assert bip22==[[14,8]]
    assert comb(13,2)+comb(7,2)+2*(13+2)+1<137
    nonbip22=max(comb(a-1,2)+comb(b-1,2)+min(a,b)-1 for a in range(1,13)
                 for b in range(1,13) if a+b==22)
    assert nonbip22==100 and nonbip22+2*(11+2)+1<137
    assert 100+2*12+1<137
    assert 14+24//2>16
    val30=[]
    for l in range(0,19,2):
        for a in range(1,25):
            b=32-l-a
            if 1<=b<=a:
                z=upper(l,a,b,24,b-1)
                if z>=302-l//2:val30.append([l,a,b,z])
    assert len(val30)==64 and min(q[0] for q in val30)==4 and max(q[1] for q in val30)==21
    return dict(bip22_remaining_at_two=bip22,nonbip22_max_high_only=nonbip22,
                possible_ordinary30=val30)
if __name__=='__main__':
    d=make()
    if argv[1:]==['--emit']:print(json.dumps(d,separators=(',',':')))
    else:
        assert d==json.loads((Path(__file__).parent.parent/'certificates/bounds.json').read_text())
        print('All three candidates require ordinary line graphs and at least four low neighbors per high vertex.')
