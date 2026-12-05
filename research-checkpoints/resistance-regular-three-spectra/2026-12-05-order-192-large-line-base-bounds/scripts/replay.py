from math import comb
from itertools import product
from pathlib import Path
from sys import argv
import json

def calc():
    l=16
    tab=[]
    for a in range(8,14):
        b=16-a
        A,B=16-a,16-b
        assert A>=3 and B>=3
        for ha,hb in product(range(A+1),range(B+1)):
            assert ha*B+hb*A-ha*hb>=ha+hb
        for g in range(b):
            extra=min(l,2*(a+b-2-2*g))
            z=comb(a-1,2)+comb(b-1,2)+g+comb(l,2)+A*(a-1)+B*(b-1)+extra
            tab.append([a,b,g,z])
    assert max(t[-1] for t in tab)==293
    b12=[]
    for b in (1,2):
        a=16-b;A=16-a
        h=comb(a-1,2)+comb(b-1,2)+b-1
        per_a=a-1+min(2,b-1)
        per_b=b-1+2
        u=h+A*per_a+(16-A)*per_b+comb(l,2)
        assert u<294
        b12.append([a,b,u])
    assert len(tab)==33
    t22=[];maxima={}
    for low in (6,8,10):
        highmax=0
        for a in range(3,12):
            b=24-low-a
            if not 3<=b<=a:continue
            A,B=12-a,12-b
            for g in range(b):
                E,F=b-1-g,a-1-g
                best=0
                for x in (range(A+1) if E>=2 else (0,)):
                    for y in (range(B+1) if F>=2 else (0,)):
                        ex=min(A*min(1,E)+x,2*E)
                        ey=min(B*min(1,F)+y,2*F)
                        if ex<2*x or ey<2*y:continue
                        best=max(best,ex+ey-(x*B+y*A-x*y))
                z=comb(a-1,2)+comb(b-1,2)+g+comb(low,2)+A*(a-1)+B*(b-1)+best
                highmax=max(highmax,z)
                if z>=138-low//2:t22.append([low,a,b,g,z])
        maxima[str(low)]=highmax
    assert maxima=={'6':131,'8':139,'10':148}
    assert min(a[0] for a in t22)==8 and max(a[1] for a in t22)==10 and min(a[2] for a in t22)==4
    from fractions import Fraction as F
    n=25
    for s in (1,2,3):
        assert 1-F(3*s,n)>0
        assert (1-F(3*s,n))**2 > F(9,n)*(3-s+F(s*s,n))
    assert F(2)/(1-F(4,n))<3 and 2-F(18,n)>1
    pairs=[]
    for a in range(10,15):
        b=20-a
        for C in range(8,17):
            A,B=C-a,24-C-b
            if min(A,B)<0:continue
            best=0
            for x,y in product(range(A+1),range(B+1)):
                ex=min(A+x,2*(b-1));ey=min(B+y,2*(a-1))
                if ex<2*x or ey<2*y:continue
                best=max(best,ex+ey-(x*B+y*A-x*y))
            upper=comb(a-1,2)+comb(b-1,2)+A*(a-1)+B*(b-1)+comb(4,2)+best
            pairs.append([a,b,C,upper])
    assert max(q[-1] for q in pairs)==134 and max(q[-1] for q in pairs)<136
    assert 7+1+6<16 and 4*2<12
    bip30=[]
    for low in (4,6):
        umax=0
        for a in range(3,22):
            b=32-low-a
            if not 3<=b<=a:continue
            for C in range(8,25):
                A,B=C-a,32-C-b
                if min(A,B)<0:continue
                u=0
                for x,y in product(range(A+1),range(B+1)):
                    ex=min(A+x,2*(b-1));ey=min(B+y,2*(a-1))
                    if ex>=2*x and ey>=2*y:u=max(u,ex+ey-(x*B+y*A-x*y))
                z=comb(a-1,2)+comb(b-1,2)+A*(a-1)+B*(b-1)+comb(low,2)+u
                umax=max(umax,z)
        assert umax<302-low//2
        bip30.append([low,umax])
    assert bip30==[[4,282],[6,289]]
    return dict(l16_regular_endpoints=tab,l16_small_endpoint=b12,target=294,
                large_nonbipartite21_22_maxima=maxima,large_nonbipartite21_22_retained=t22,
                large_bipartite21_22_l4_bounds=pairs,large_bipartite29_30_l4_l6_bounds=bip30)
if __name__=='__main__':
    c=calc()
    if argv[1:]==['--emit']:print(json.dumps(c,separators=(',',':')))
    else:
        assert c==json.loads((Path(__file__).parent.parent/'certificates/triangle-bounds.json').read_text())
        print('Order >=13 nonbipartite: l=16 impossible; all edges have l=18 and the base is 7-regular.')
