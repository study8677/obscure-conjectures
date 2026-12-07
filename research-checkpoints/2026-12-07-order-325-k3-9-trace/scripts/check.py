from fractions import Fraction as F
for k in (1,2):
    assert k-F(k*k,12)==F(11*k,12)-F(int(k==2),6)
for k in range(9):
    assert k-F(k*k,12)>=F(k,3)>=F(11*k,36)
for M,d,q,t in [(35,3,F(251,4),F(229,420)),(39,6,F(293,4),F(403,500))]:
    assert F(11,9)*(F(9*M,4)-27)-F(d,6)==q
    assert (54+q-99-F((M-9)*9*M,4*325))/(M-14)==t
    print(M,d,q,t)
