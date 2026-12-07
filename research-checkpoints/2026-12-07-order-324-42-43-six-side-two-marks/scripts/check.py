from fractions import Fraction as F
def main():
    t=6
    triples=[]
    for s in range(21,45):
        v=s+t
        for p in (0,1):
            cap_small=s-(s-p)%2
            cap_large=t-(t-p)%2
            caps=[k*cap_small+(t-k)*(12+(p if k<6 else -p)) for k in range(7)]
            for N in range(v-1,min(188,s*t,s*cap_large,max(caps))+1):
                if N%2!=s*p%2 or N%2!=t*p%2:continue
                outside=188-N
                dmax=min(42,2*((outside-1)//2)) if outside else 0
                low_cost=max(F(outside,24),F(outside,2+dmax))
                if F(s*t,v)+low_cost<=F(36,5):
                    triples.append((s,p,N,(272+2*N-45*t)//(s-t)))
    assert len(triples)==605
    assert min(s for s,p,N,k in triples)==22
    assert min(N for s,p,N,k in triples)==130
    # At v=28 each rational test squares the isolation bound for m marks.
    for m in range(3):
        assert 1-F(3*m,28)>0
        assert F(9,28)*(3-m+F(m*m,28)) < (1-F(3*m,28))**2
    assert F(18,28)<1
    assert F(4*22+6,9)>F(36,5)
    assert 2-F(40,81)>0 and 44+102+F(40,9)*F(94,45)>147
    assert 0<F(6,5)<F(36,5)
    survivors=[(s,p,N,k) for s,p,N,k in triples if k>=13]
    assert all(p==0 and 22<=s<=35 and 13<=k<=16 for s,p,N,k in survivors)
    print(f'{len(triples)} coarse triples, {len(survivors)} after the degree floor; even parity only')
    print('Three-site marks excluded for t=6; large side 22..35; weighted degree 13..16')
if __name__=='__main__':
    main()
