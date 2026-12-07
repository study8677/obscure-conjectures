from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
import runpy

p = Path(__file__).resolve().parents[2] / '2026-12-07-order-324-41-43-six-side-union-contrast'
U = runpy.run_path(str(p / 'scripts/check.py'))
published = {tuple(item[0]) for item in U['out']}
active = {tuple(z[:7]) for z in U['rows']} - published
assert len(active) == 921

limits = {
    24: (126,126), 25: (126,126), 26: (130,136), 27: (132,136),
    28: (136,146), 29: (140,146), 30: (144,156), 31: (148,156),
    32: (152,166), 33: (156,166), 34: (160,172), 35: (164,172),
}
profiles = {(s,5,N,10,3,3,0) for s,(lo,hi) in limits.items()
            for N in range(lo,hi+1,2)}
assert len(profiles) == 57 and profiles <= active

def margin(s, N, H, d, j):
    z = F(j, 32)
    beta = 1-z*z
    T = 9*s-N
    delta = 5*s-sum(H)
    bounds = [(h, max(0,d+h-s), min(d,h)) for h in H]

    def maximum(coefficient):
        return sum(
            max((x+z*(h-x))**2/(h-9)+beta*coefficient*(d-x)
                for x in (a,b)) for h,a,b in bounds
        )

    A = min(3*d+delta, 3*d+2*min(delta,5*d), T-5*(s-d))
    upper = z*z*T + min(beta*A+maximum(0),
                        beta*3*d+maximum(1), beta*3*d+maximum(2))
    return F(d*d,9-d)-upper

total = elementary = verified = 0
margins = []
for s,mode,N,k,f,g,parity in sorted(profiles):
    before = verified
    for seq in combinations_with_replacement(range(2, min(s,35)+1,2),6):
        if sum(seq) != N:
            continue
        total += 1
        H = tuple(x for x in seq if x >= 10)
        if len(H) > mode:
            elementary += 1
            continue
        assert len(H) == mode
        d = seq[0]
        assert d <= 8
        delta = 5*s-sum(H)
        factor = sum(F(1,h-9) for h in H)
        if d*d > (9-d)*(3*d+2*min(delta,5*d)+d*d*factor):
            elementary += 1
            continue
        witness = next((m for j in range(-32,33)
                        if (m := margin(s,N,H,d,j)) > 0), None)
        assert witness is not None, (s,N,seq)
        margins.append(witness)
        verified += 1
    assert verified > before
assert (total,elementary,verified) == (7150,6484,666)
assert min(margins) == F(687,454784)
assert margin(24,126,(24,)*5,6,-11) == F(693,512)
import json
census={'baseline':len(active),'excluded_profiles':len(profiles),'remaining_profiles':len(active-profiles),
        'enumerated_degree_sequences':total,'earlier_elementary_exclusions':elementary,
        'local_deficit_exclusions':verified,'smallest_positive_grid_margin':str(min(margins))}
assert census==json.loads((Path(__file__).resolve().parents[1]/'certificates/census.json').read_text())
print(census)
print('PASS: 57 additional profiles; 864 remain at the pinned baseline')

