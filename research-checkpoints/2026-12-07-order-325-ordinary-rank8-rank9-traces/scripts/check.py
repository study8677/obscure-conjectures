from fractions import Fraction as F
# Rank 8: three singleton-negative residues with an empty-negative type
# would require remaining P dot -7/4 from residual squared norm 1/4.
assert F(1,4)*(F(65,7)-2-F(3,4))<F(49,16)
assert max(8,2+2)==8
# Rank 9: exact discrete deficit envelope.
num=[9+8,12,5+12,10+6,15]
assert max(num)==17
rows={}
for M in (35,39):
    for r,loss in [(8,F(8)),(9,F(17,4))]:
        lo=F(r*M,2)-loss
        t=(lo-9*r-F((M-9)*r*M,4*325))/(M-14)
        rows[M,r]=t
        print(f"{M=} {r=} trace_lower={lo} middle_trace_lower={t}")
assert rows=={(35,8):F(272,105),(39,8):F(344,125),
              (35,9):F(1319,420),(39,9):F(1643,500)}
assert rows[39,9]+rows[39,8]>6 and 2*rows[39,9]>6
