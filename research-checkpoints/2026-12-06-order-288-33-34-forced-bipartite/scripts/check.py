import ast
from pathlib import Path
from fractions import Fraction as F
from math import comb

modes=Path('certificates/modes.txt').read_text().splitlines()
line=next(s for s in modes if s.startswith('(288, 33, 34,') and 'bipartite only 0 ' in s)
M=ast.literal_eval(line.rsplit(' modes ',1)[1])
families={(A,B):[t for t,r in T] for k,A,B,T in M if A in (5,6,7) or B in (5,6,7)}
assert families=={(5,7):[0,4],(6,6):[0,4,5],(7,7):[6]}
assert all(A<=4 and B>=8 for k,A,B,T in M if (A,B) not in families)
print('Small modes:', sorted(families.items()))
assert all(n*(7-n) > 6 for n in range(2,6))
assert 5*2==10
assert all(7-F(49,B)>3 for B in range(14,300))
rmin=lambda A,B,t:2*(405-comb(A-1,2)-comb(B-1,2)-t)-23*(36-A-B)
checks=[
    ('(5,7) bipartite, at least 24 hosts',rmin(5,7,0),24*8),
    ('(6,6) bipartite, at least 14 hosts',rmin(6,6,0),24*8),
    ('(6,6) nonbipartite, at least 13 hosts',rmin(6,6,5),24*7),
    ('K8 minus matching',rmin(6,6,4),24*6+4+2*2*3+4*2*2),
    ('Two K6 joined by matching',rmin(6,6,5),24*7+6*3),
]
for label,need,upper in checks:
    assert need>upper
    print(f'{label}: minimum {need}; upper bound {upper}.')
print('Together with the four complete-base exclusions, all three small-host modes fail.')
