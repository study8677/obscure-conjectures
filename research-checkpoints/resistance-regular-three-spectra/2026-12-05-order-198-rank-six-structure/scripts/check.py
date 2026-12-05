from fractions import Fraction
from math import comb,ceil,isqrt
import json
N,d,e,j,a,b=198,15,16,3,11,18
low,high=90,108
q,s=[v*(v+1-a-b)+a*b-a*b//N for v in (d,e)]
assert (q,s)==(2,5)
assert (j-a)*(j-b)==120 and j*a*b//N==3
assert isqrt(q*s)==3
for k in range(1,17,2):
    for initial_extra,min_t in [(0,k+1),(4,k+5),(5,k+6)]:
        assert e+k+initial_extra-min_t==j*s
assert 3*7>j*s and 8*4-7>j*q
assert d-1-(j*q-4)==12 and 13*4>j*q
assert 3*6>j*s and 7*3-8>j*q
det=Fraction(120**6,4*(comb(108,6)+90*comb(108,5)))
assert ceil(det)==63
print(json.dumps({'class_counts':[low,high],'norms_squared':[q,s],
                  'mandatory_high_profile_copies':3,'minimum_dot':-1,
                  'eligible_determinant_floor':ceil(det)},sort_keys=True,indent=2))
