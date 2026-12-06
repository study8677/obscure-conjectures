from fractions import Fraction as F
from math import comb
assert 4-F(16,17)>3
assert int(F(2)/(1-F(4,16)))==2
assert F(81,16)-6<0
assert F(4)-F(16,16)==3
assert F(2)-F(12,16)>1
assert 28-2*4==20 and 20+1>20
k=36-14-2
cap_pair=26-(14-2)
least_clean=14-(7-1)*2
assert least_clean>=2
Mmin=(2*8-2*2)//2
required=2*(405-comb(13,2))-23*k
for M in range(Mmin,k+1):
    N=k-M
    upper=min(13*cap_pair+M+4,13*N+4+4*M)
    assert upper<required
    print('M',M,'N',N,'upper',upper,'required',required)
assert required==194
print('The two-weight-14 list is impossible.')
