from fractions import Fraction as F
from itertools import combinations_with_replacement

N, H = 315, 59
assert F(N, 42) == F(15, 2)
assert 40 * 16 - 8 * 16 == 512 and (8 * 16) // (16 - 11) == 25
assert 18 + 12 == 30 and 12 + 22 * 4 == 100
assert all(21*t > 13*t + 88 for t in range(12, H+2))
assert H-45 == 14 and H-55 == 4 and H-52 == 7
assert all(s*(18-s) > H for s in range(5, 14))
assert F(16, 2) > F(N, 42)
assert [t for t in range(14, H+1) if F(14*t, 14+t) <= F(N,42)] == [14,15,16]
assert [t for t in range(15, H+1) if F(15*t, 15+t) <= F(N,42)] == [15]
assert 14*4+2*(14-4)==76 and 15*3+3*(15-3)==81
assert 4*15>H and H-4*14<17 and H-3*16<17
print('frame, nonbipartite remainders, and bipartite side bounds: PASS')

forbidden = {17,19,21,23,25}
bounds = []
for j in sorted(forbidden):
    assert all(3-r+F(r*r,j+1) < 0 for r in range(4,j-2))
    assert j-4 > 12
    f = max(f for f in range(257) if f <= 1 or j-4+f-2 <= 18)
    low = min(512-(j-1)*(j-14)-16*(a-1)-13*(42-j-a) for a in range(1,4))
    cap = f*(j-3)
    assert low > cap
    bounds.append((j,low,cap))
print('forbidden host (degree, required, available):', bounds)

stars = list(range(17,30,2))
three_stars = [p for p in combinations_with_replacement(stars,3) if sum(p)==H]
assert three_stars and all(forbidden.intersection(p) for p in three_stars)
two = [(t,H-2*t) for t in range(16,31,2) if H-2*t>=17]
assert all(17<=r<32 and r<34 for t,r in two)
assert [p for p in two if p[1] not in forbidden] == [(16,27)]
three = [p for p in combinations_with_replacement(range(15,30,2),3)
         if sum(p)==H and not forbidden.intersection(p)]
assert three == [(15,15,29)]
assert H-3*15 == 14
print('surviving base patterns:', [(16,27)], three)

assert F(18,4)>3 and F(4*(18-4),18)>3
assert all(F((d+3)*(18-d),18)>3 for d in (1,2,3))
final = []
for j,a,k,overlap in [(16,2,24,14),(15,3,24,15)]:
    assert j+a+k==42 and overlap>12
    f = max(f for f in range(257) if f<=1 or overlap+f-2<=18)
    lower = 512-(j-1)*(j-14)-16*(a-1)-13*k
    upper = f*(j-3)
    assert lower > upper
    final.append((j,lower,upper))
print('final hosts (degree, required, available):',final)
print('Excluded: order 315, degrees 39/40, roots 8/30/42, rank 4 at root 8.')
