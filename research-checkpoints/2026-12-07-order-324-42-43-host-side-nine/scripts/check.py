from fractions import Fraction as F
def main():
    poss=[]
    for s in range(17,41):
        for p in (0,1):
            h=s-(s+p)%2
            for n in range(min(188,10*s,6*h+4*(12+p))+1):
                if n%2 or n%2!=s*p%2:continue
                if F(10*s,s+10)+F(188-n,24)<=F(324,45):poss.append((s,p,n))
    assert poss==[(24,0,186),(24,0,188),(24,1,186),(24,1,188),(25,0,188)]
    assert all(F(10*s,s+10)+F(1,2)>F(324,45) for s in (24,25))
    assert 5*23+5*13<188 and 6*23+4*11<188
    assert max(F(d*d,d-13) for d in (20,22,24))==F(400,7)
    assert F(325-188)+6*F(400,7)<576
    assert F(60)+F(6*144,11)<144
    ordinary=max(2*c+F((12-c)**2,11) for c in range(2))
    deficient=max(2*c+F((12-c)**2,9) for c in range(4))
    assert ordinary==F(144,11) and deficient==16
    bounds=[60+6*ordinary,60+5*ordinary+deficient]
    assert all(n<144 for n in bounds)
    print('5 coarse size cases; all excluded')
    print('both final Schur cost caps',*[str(n) for n in bounds],'< 144')
if __name__=='__main__':
    main()
