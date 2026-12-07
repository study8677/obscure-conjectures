"""Recompute the finite arithmetic in PROOF.md, without graph/Lean packages."""
from itertools import product

for p in range(1, 5):
    assert 2 * (6-p) > 7-p
assert max(d + 8 * (8-d) for d in range(5, 10)) == 29
assert max(4*k + 2*(9-k) for k in (4, 5)) == 28
assert 40-9 == 31
print("rank16: p=1..4, pair-bound sums <=29 or <=28, required >=31")

assert 5*10+20 == 70
assert 6*9+19 == 73
ds = [4]*7 + [5]*2
assert sum(ds) == 38
assert sum(d*(d-1)//2 for d in ds) == 43+19 == 62
assert 3*2 > 2**2
print("rank15: order 73 forces exactly 62 wedges and at least three modes")

checks = []
for p in range(5):
    cap = 72+p
    n = 0
    for a,b,c in product(range(68,74), range(68,74), range(cap+1)):
        if a+b+c < 221:
            continue
        n += 1
        assert p+(3 if a==73 else 2)+(3 if b==73 else 2) >= 9
    checks.append(n)
assert checks == [0,0,0,1,4], checks
print("potential order packings by rank16 mode count:", *checks)
