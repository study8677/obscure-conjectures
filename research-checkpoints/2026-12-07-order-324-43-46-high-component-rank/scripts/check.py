from math import comb
from itertools import combinations, product

def main():
    n_low,n_high,d_low,d_high=22,302,43,46
    deficit=n_low*d_low
    R=sum((1,5,38))
    assert R==44 and deficit==946 and d_high-n_low==24
    assert n_high*4>deficit
    sizes=[(s,45-s) for s in range(46) if s*(45-s)>=n_high]
    minimum=min(s*t for s,t in sizes)
    assert minimum==324
    assert 3*n_high+2*(minimum-n_high)==950>deficit
    print(len(sizes),'ordered bipartitions; minimum base capacity',minimum,
          '; deficit at least',950)
    assert 2*23-4<43 and 2*24-4>=43
    assert 44-24-1<24 and 24+14+14>44
    out24=max(m for m in range(303) if 2*(302-m)+10*m<=946)
    out25=946//11
    assert (out24,out25)==(42,86)
    print('outside dominant component caps',out24,out25)
    roots=set()
    for i,j in combinations(range(8),2):
        for x,y in product((-2,2),repeat=2):
            v=[0]*8
            v[i],v[j]=x,y
            roots.add(tuple(v))
    roots.update(r for r in product((-1,1),repeat=8) if r.count(-1)%2==0)
    assert len(roots)==240
    def dot(x,y):return sum(a*b for a,b in zip(x,y))
    for x in roots:
        assert dot(x,x)==8
        around={y for y in roots if dot(x,y)==4}
        assert len(around)==56
        for y in around:
            partner=tuple(a-b for a,b in zip(x,y))
            assert partner in around and partner!=y and dot(y,partner)==-4
    assert max(comb(v,2)+2*44 for v in range(1,15))<216
    for v in range(15,45):
        for a in range(45-v):
            assert v*(v-1)-(v-6)*(v-14)+4*a<=19*(v+a)-84
    assert min(r for r in range(45) if 19*r-84>=2*216)==28
    assert min(r for r in range(45) if 19*r-84>=2*250)==31
    assert deficit//18==52 and n_high-deficit//18==250
    assert 44-31<14 and 52//25==2
    print('240 E8 roots; exceptional degree cap',28)
    print('dominant rank floor',31,'; vertex floor',250,'; exceptional component cap',2)
if __name__=='__main__':
    main()
