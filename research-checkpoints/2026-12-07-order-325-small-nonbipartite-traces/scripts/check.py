from fractions import Fraction as F
expect={(35,5):F(43,42),(35,6):F(101,70),(35,7):F(29,15),
        (39,5):F(61,50),(39,6):F(411,250),(39,7):F(266,125)}
for r,d in [(5,F(35,2)),(6,F(33,2)),(7,F(14))]:
    gen=[]
    for j in (0,1):
        h=[n for n in range(12) if n*(2+n*(1-F(r,4)))>0 or
           (n*(2+n*(1-F(r,4)))==0 and F(1)-F(r,4)+F(j,2)==0)]
        gen.append(max(h))
    assert F(r,4)*gen[0]+r*F(r-4,4)*gen[1]==d
    for M in (35,39):
        lo=F(r*M,2)-d
        t=(lo-9*r-F((M-9)*r*M,4*325))/(M-14)
        assert t==expect[M,r]
        print(f"{M=} {r=} deficit={d} trace_lower={lo} middle_lower={t}")
