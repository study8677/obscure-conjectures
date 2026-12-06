from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import sys

def check_arithmetic():
    roots=(2,32,40)
    s=sum(roots)
    b=sum(x*y for x,y in combinations(roots,2))
    prod=2*32*40
    assert (s,b,prod,prod//320)==(74,1424,2560,8)
    assert [d*d+d-72*d+1280-4 for d in (36,37)]==[16,18]
    for x,y,k,t in ((36,36,16,2),(36,37,-19,3),(37,37,-55,4)):
        K=s*(x+y)-(x*x+x*y+y*y)-b
        f=x+y-37
        assert (K, (x+y-1-K-8+f-1)//f)==(k,t)
        assert t+72-x-y-4==-2
    assert Fraction(120,290)**2 < Fraction(2,5)
    assert [s for s in range(12) if 4*s-22 <= s and 24**2<=4*(132+2*s)] == [6,7]
    assert Fraction(7*(2-Fraction(8,15)),22)==1-Fraction(8,15)
    assert 90-56==34 and 34%2!=7%2

def main(path):
    check_arithmetic()
    pairs=list(combinations(range(6),2))
    roster=[]
    for line in Path(path).read_text().splitlines():
        parts=line.split(); assert len(parts)==24
        edge=list(map(int,parts[:15])); assert parts[15]=='D' and parts[17]=='weights'
        D=int(parts[16]); w=list(map(int,parts[18:])); assert w==[D]*6
        E=[[0]*6 for _ in range(6)]
        for (i,j),p in zip(pairs,edge): E[i][j]=E[j][i]=p+4
        assert [sum(row) for row in E]==[2]*6
        roster.append(E)
    assert len(roster)==4
    n=0; sharp=[]
    for x in product(range(-4,17),repeat=5):
        y=-sum(x)
        if not -4<=y<=16: continue
        v=(*x,y); n+=1
        sq=sum(t*t for t in v)
        assert sq<=320
        if sq==320:
            assert sorted(v)==[-4,-4,-4,-4,0,16]
            for E in roster:
                i=v.index(16)
                ev=sum(t*b for t,b in zip(E[i],v))
                assert ev>=-8 and ev!=-2*v[i]
            sharp.append(v)
    assert len(sharp)==30
    print('four exact simplex Gram types; all have weighted degree two')
    print(f'{n} bounded zero-sum codes checked; 30 sharp cases violate Ev=-2v')
    print('order 320, degrees 36/37, least positive root 2: excluded')

main(sys.argv[1])
