from fractions import Fraction as F
for J,p,max_test,allowed in [(14,7,44,[1,2,3,4,5,6]),(16,8,48,[2,3,4,5,6])]:
    a=F(p+1,4)+F(3,68)
    assert [d for d in range(1,p+1) if any(abs(e-a+F(d,2))<=3-a for e in (0,1))]==allowed
    assert a>2 and a-3<0
    for M in range(36,max_test+1,2):
        alpha=F(M,4)-6
        I=48-J-M//2
        K=320-J-I-M
        q=28-alpha
        W=50*(48-J)-2*(3*J-32)+(2*J-88)*alpha
        assert I>0 and K>0
        H=W-50*I
        assert 25-2*H/M-(J*q+W-25*I)/K<0
        E=J*q*q+625*I+H*H/M+(J*q+W-25*I)**2/K
        assert E>1584*q
        print(J,M,E-1584*q)
for k,v in [(3,-2),(5,-2),(7,14)]:
    assert ((8-2*k)**2-8)//2==v
assert 896==7*128 and F(896,22)<46
assert 28*256==7168 and F(7168,184)<50
print('both surviving paired host weights excluded')
