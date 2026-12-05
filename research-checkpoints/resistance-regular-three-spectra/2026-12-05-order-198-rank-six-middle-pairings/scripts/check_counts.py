from fractions import Fraction as F
from math import comb,isqrt
import json
out={}
assert isqrt(2*5)==3
for k in (1,3,5,7):
    T=(129-k)//2
    pair=[]
    for a in range(1,(18-k)//2+1):
        b=18-k-a
        if T-6*k<=comb(a-1,2)+comb(b-1,2)<=T:pair.append((a,b))
    out[k]=pair
assert out=={1:[(5,12)],3:[(3,12),(4,11)],5:[(1,12),(2,11),(3,10)],
             7:[(1,10),(2,9),(3,8)]}
assert all(F(2*m*(17-2*m),17)>3 for m in (2,3,4))
assert 2*8>14 and 8-1<7+1 and 12-2>9
remaining={k:[(a,b) for a,b in pairs if b not in (8,12)] for k,pairs in out.items() if k>1}
assert remaining=={3:[(4,11)],5:[(2,11),(3,10)],7:[(1,10),(2,9)]}
print(json.dumps({'base_degree_pairs':out,'remaining_pairs':remaining,'one_low_neighbor_in_line_component':False},sort_keys=True,indent=2))
