n = 282
for d, h, s, t, H in ((33,36,68,1128,72),(91,99,189,8883,100)):
    D = 4-2*s+t
    A, B = (n*(j*j+(1-s)*j+t)-t for j in (d,h))
    assert 0 < A < B and (n-H)*A+H*B == n*D
    assert B>t and H>2
    if d==91:
        assert (A,B)==(141*7**2,141*9**2)
        assert H*9%7!=0
        print(d,h,'A B H remainder',A,B,H,H*9%7)
    else:
        assert B==4*A
        assert (n-H-2*H)%2==0
        plus=(n-H-2*H)//2
        minus=n-H-plus
        assert (plus,minus)==(33,177)
        assert minus>plus and t==2*A
        print(d,h,'A B H positive negative mixed-codegree',A,B,H,plus,minus,(t-2*A)//n)
