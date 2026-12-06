from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys,json

J=20
allowed=[r for r in range(4,J+1) if r-F(r*r,J+1)<=3]
assert allowed==[18,19,20]
# The only potentially nonadjacent heavy pair has 18 hits each and overlap 16.
u=18-F(18**2,21); g=16-F(18**2,21)
assert g>3-u>=0
# Each heavy-clique pair shares at least 16 highs and h-2 heavy lows.
h=20-16+2
assert h==6
modes=[]
for k in range(12,27,2):
    A=20-k
    if A<1: continue
    lo=576-19*8-10*(A-1)-2*k-h*17
    assert lo>14*k
    modes.append([A,k,lo,14*k])

def K(n,j,d):
    return sum((-1)**i*comb(d,i)*comb(n-d,j-i)
               for i in range(j+1) if i<=d and j-i<=n-d)
f=lambda d:F(K(10,2,d),3)
assert [f(d) for d in (4,6)]==[-1,-1]
m=f(0)+1
assert m==16 and m+2<20 and m+0<20
g=lambda a,b:F(K(8,1,a)*(-1)**b,2)+F(K(8,2,a),4)
assert [g(a,b) for a,b in ((4,0),(6,0),(2,1),(4,1))]==[-1]*4
n=g(0,0)+1
assert n==12 and n+6<20
a={'ordinary_modes':modes,'heavy_clique_max':h,
   'half_low_code_bound_all_paired':int(m),'half_low_code_bound_nine_pairs_no_port_edge':int(n),
   'half_low_code_bound_nine_pairs_port_edge':int(m)}
print(json.dumps(a,indent=2,sort_keys=True))
if len(sys.argv)>1: assert json.loads(Path(sys.argv[1]).read_text())==a
