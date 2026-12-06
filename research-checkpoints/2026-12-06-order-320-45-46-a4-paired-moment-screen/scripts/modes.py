from fractions import Fraction as F
assert (40-4)*(48-4)==1584
for J in (12,14,16):
    k=48-J
    for M in range(24,36,2):
        I=k-M//2; assert I>=0
        N=J+I+M
        a=F(M,4)-6
        D=2*(3*J-32)+(88-2*J)*a
        B=J*(28-a)+25*(N-J)-D
        C=J*(28-a)**2+625*(N-J)-50*D
        gap=C+B**2/(320-N)-1584*(28-a)
        assert B>0 and gap>0
        print(J,M,gap)
print('weight twelve excluded; remaining paired hosts require at least 36 half-lows')
