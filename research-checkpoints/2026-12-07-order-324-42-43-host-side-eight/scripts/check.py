from fractions import Fraction as F
from itertools import product

def shape():
    good=[]
    for s in range(18,42):
        v=s+9
        for p in (0,1):
            cap_small=s-(s-p)%2
            cap_large=9-(9-p)%2
            caps=[k*cap_small+(9-k)*(12+(p if k<6 else -p)) for k in range(7)]
            for n in range(v-1,min(188,9*s,s*cap_large,max(caps))+1):
                if n%2!=9*p%2 or n%2!=s*p%2:continue
                j=188-n
                cap=min(42,2*((j-1)//2)) if j else 0
                if F(9*s,v)+max(F(j,24),F(j,2+cap))<=F(36,5):
                    good.append((s,p,n))
    assert good==[(s,0,188) for s in range(26,37)]
    return good

def main():
    print('coarse (s,parity,N)',shape())
    term={d:max(2*c+F((12-c)**2,d-13) for c in range(28-d)) for d in (22,24,26)}
    assert term[26]==F(147,13) and max(term.values())==16
    assert 60+4*term[26]+2*16 <144
    print('small-host Schur upper',60+4*term[26]+2*16)
    assert F(188)+109*(1-F(4,37))>264
    opts=set()
    for ap,am,bp,bm in product(range(4),repeat=4):
        if ap+am+bp+bm!=3 or (am and not bp) or (bm and not ap):continue
        a,b=ap-am,bp-bm
        opts.add((F(1-b,a-b),a,b))
    assert {x for x,a,b in opts}=={F(0),F(1),F(1,3),F(2,3)}
    for s in range(28,37):
        got={(x,a,b) for x,a,b in opts if s*x*x+9*(1-x)**2<=F(36,5)}
        assert got==({(F(1,3),3,0),(F(1,3),-1,2)} if s==28 else set())
    assert F(36,5)-F(64,9)==F(4,45)
    assert [q for q in (-2,-1,1,2) if 5*(3-q)**2<=8]==[2]
    assert [q for q in range(-4,5) if 5*(3-q)**2<=4]==[3]
    assert 45*F(4,45)*3==12 and 270-188-12==70
    assert 2*12+70<13*12
    print('unmarked trace budget and two three-site types checked')
    print('residual trace at most 94; minimum 156')
if __name__=='__main__':
    main()
