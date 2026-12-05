"""Compute an exact certificate of every finite step in PROOF.md."""
from fractions import Fraction as Q
from itertools import product
import json

n, low, high = 128, 45, 46
mult = {0: 1, 8: 1, 36: 19, 48: 107}
high_count = sum(t*m for t,m in mult.items()) - low*n
low_count = n - high_count
assert (low_count, high_count) == (60, 68)
shift = Q(36*48, n)
coef = (8-36)*(8-48)
sq = tuple(2*(d*d-83*d+1728-shift) for d in (low,high))
assert sq == (9,25)
norm = low_count*sq[0]+high_count*sq[1]
assert norm == 2*coef
xp = 5
row_scale = Q(48,n)
x_scale = Q(40,norm)
dist2 = 4-2-x_scale*(2*xp)**2
pnorm2 = 2-row_scale-x_scale*xp*xp
allowed = {
    x: [v for v in (-1,0,1) if (v-x_scale*2*xp*x)**2 <= dist2*pnorm2]
    for x in (-5,5)
}
assert allowed == {-5: [-1], 5: [1]}
opposite_edge_cn = 12 - 4 + shift - Q(25,2)
exclusive_low = 2*high - high_count - 2*opposite_edge_cn
ax_upper = xp*(high_count-2) - 2*xp + 3*exclusive_low
ax_required = 2*(high-8)*xp
assert opposite_edge_cn == 9 and exclusive_low == 6 and ax_upper < ax_required

rows = []
for h in range(high_count//2,high_count+1):
    for l in range(low_count+1):
        if 5*(2*h-high_count)+3*(2*l-low_count) != 0:
            continue
        if min(h,high_count-h) < 27:
            continue
        types = [(z,s,w) for z in range(h) for w in range(low_count-l+1)
                 if 0 <= (s := high-z-w) <= l and 5*z+3*s-3*w == 190]
        assert types and all(z < h-1 for z,s,w in types)
        min_common = min(max(0,z+zz-(h-2))+max(0,s+ss-l)
                         for (z,s,w),(zz,ss,ww) in product(types,repeat=2)
                         if max(z,zz) <= h-2)
        assert min_common > 26
        rows.append(dict(h=h, l=l, local_types=types,
                         minimum_common_neighbors=min_common))
assert [(r['h'],r['l']) for r in rows] == [(34,30),(37,25),(40,20)]
def rs(x): return str(x)
print(json.dumps({
    "order": n, "low_high_counts": [low_count, high_count],
    "x_norm_squared": rs(norm), "opposite_edge_projection_product": rs(dist2*pnorm2),
    "allowed_adjacency_differences": allowed, "opposite_edge_common_neighbors": rs(opposite_edge_cn),
    "opposite_edge_Ax_difference_upper": rs(ax_upper),
    "opposite_edge_Ax_difference_required": ax_required,
    "same_sign_cases": rows,
}, sort_keys=True, indent=2))
