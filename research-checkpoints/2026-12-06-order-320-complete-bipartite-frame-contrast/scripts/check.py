from fractions import Fraction as F
ROWS=((38,4,32,40,72,3,9),(38,4,32,40,72,2,10),
      (46,4,40,48,60,2,10),(58,4,52,60,108,2,11))
for h,a,b,c,H,A,B in ROWS:
    d=F(b*c,320)
    def P(x):return x*x+x-(b+c)*x+b*c-d
    p,pl=P(h),P(h-1)
    delta=p-(max(F(z)-d for z in range(321) if (z-d)**2<=p*pl))
    k=c-A-B
    available=a*p-k*delta
    aliases=h-k-available+1
    assert available==4 and aliases>6 and A<aliases<=B<2*aliases
    gamma=p/(b-a)+F(c,320)
    assert gamma>F(6,7)
    J=b+c-2*h-d
    # Pair of highs at the same smaller host.
    q=p-J-(A-2)-k
    eta,mu=c-b,c-a
    if A==2:
        cases=range(0,int(available-q)+1)
        assert q>=1
    else:
        assert A==3 and q==1
        # Any deficit q gives identical mixed neighborhoods (nu=0).
        # Otherwise both deficits at every mark are at least q+1 and sum <= 4.
        assert 2*(q+1)==available
        cases=(0,1)
    bounds=[]
    for nu in cases:
        lam=B+nu
        needed=(lam-eta)*(mu-lam)+nu*nu
        allowed=nu*(2*nu+2) if A==2 else (0 if nu==0 else 5)
        assert needed>allowed
        bounds.append((nu,needed,allowed))
    print(f'{h-1}/{h} roots {a},{b},{c}; K{A},{B}; mixed={k}; alias size>={aliases}; lower/upper {bounds}')
print('all four complete components excluded by exact frame-contrast bounds')
