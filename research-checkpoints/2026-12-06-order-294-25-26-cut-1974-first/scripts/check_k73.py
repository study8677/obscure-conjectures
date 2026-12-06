import json
import sys
from pathlib import Path
from bipart_mask_lp import system

A, B = 7, 3
R = [[int(k == i or k == A+j) for k in range(A+B)] for i in range(A) for j in range(B)]
rows, b, e, m, _ = system(R, A, 17, 172)
assert m == 437
v = json.loads(Path(sys.argv[1]).read_text())
y = dict(v)
assert len(v) == len(y)
assert all(type(i) is int and type(a) is int and 0 <= i < len(b) and (i < e or a >= 0) for i,a in y.items())
rhs=sum(b[i]*a for i,a in y.items())
assert rhs < 0 and all(sum(rows[i][j]*a for i,a in y.items()) >= 0 for j in range(m))

# g is the number of k=14 highs, with u weight-thirteen stars and w weight-twelve hubs.
choices = [(13*u+12*w,u,w) for u in range(5) for w in range(5)
           if w != 1 and 13*u+12*w <= (376156-189*1974)//56
           and (111-2*(13*u+12*w))%11 == 0]
assert sorted(choices) == [(39,3,0),(50,2,2)]
assert 72+(50+2)//3 > 85

# At g=50 the available rank for the b=61 degree-18 highs is at most 35.
packing=[(s,j,e) for s in range(7) for j in range(8) for e in range(7)
         if j!=1 and 9*s+8*j+10*e==61 and 9*s+5*j-j//2+6*e<=35]
assert not packing
print(f'K7,3: {m} columns, exact RHS {rhs}; both zero-q packing remnants excluded')
