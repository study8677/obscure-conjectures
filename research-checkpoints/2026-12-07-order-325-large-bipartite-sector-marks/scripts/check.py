from fractions import Fraction as F
from math import ceil

def required_mark_count(m,n,L,s):
    base=(9-F(m,n))*(n-1)
    return max(abs(s),ceil(base+max(F(abs(s),n),F(s*s,n*L))))

cases=[
    (39,84,8,42,84,2,452,F(17091,3125)),
    (39,84,5,53,63,2,507,F(2496,725)),
    (39,84,6,52,84,2,485,F(15067,3625)),
    (39,84,10,14,82,2,262,F(1057,150)),
    (39,84,9,15,84,2,237,F(158,25)),
    (35,154,7,45,77,2,440,F(2629,546)),
]
for M,H,a,b,m,k,expected,expected_t in cases:
    L=325-H
    lo,hi=ceil(F(m-k*L,b)),(m+k*L)//b
    Q=min(required_mark_count(m,a,L,a*(M-d)-m)+required_mark_count(m,b,L,b*d-m)
          for d in range(lo,hi+1))
    t=(2*m+(1-F(k,a+b))*Q-9*(a+b-1)-F((M-9)*a*b*M,325*(a+b)))/(M-14)
    assert (Q,t)==(expected,expected_t)
    status="excluded by marks" if Q>k*L else "excluded by trace" if t>(7 if M==35 else 6) else "trace lower bound"
    print(M,(a,b,m),(lo,hi),Q,t,status)
