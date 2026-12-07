"""Exact replay of the pair-space matrix and local signed-mark checks."""
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path

sites = tuple(range(12))
pairs = tuple(combinations(sites, 2))
J = set(range(4))
B = [[int(i in e) for e in pairs] for i in sites]

def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))

gram = [[dot(x, y) for y in B] for x in B]
inverse = [[F(int(i == j), 10)-F(1, 220) for j in sites] for i in sites]
assert [[dot(row, col) for col in zip(*inverse)] for row in gram] == [
    [int(i == j) for j in sites] for i in sites
]

def projection(A):
    v = [int(set(e) <= A) for e in pairs]
    bv = [dot(b, v) for b in B]
    coeff = [dot(row, bv) for row in inverse]
    return [a-dot(col, coeff) for a, col in zip(v, zip(*B), strict=True)]

projected = projection(J)
assert all(dot(row, projected) == 0 for row in B)
scaled = {}
for K in map(set, combinations(sites, 4)):
    t = len(J & K)
    value = dot(projected, projection(K))*110
    assert value == 110*t*(t-1)//2 - 99*t + 72
    assert value.denominator == 1
    scaled[str(t)] = int(value)
assert [scaled[str(t)] for t in (1, 2, 4)] == [-27, -16, 336]

# Any candidate ordinary base must use only pairs satisfying both
# edge-bit constraints. Check that each negative site can have a neighbor.
survivors = []
for k in (1, 2, 3):
    for tail in combinations(sites[1:], k-1):
        for signs in product((-1, 1), repeat=k-1):
            y = dict(zip((0, *tail), (1, *signs), strict=True))
            if k == 3 and sum(y.values()) != 2:
                continue
            if sum((-v if i in J else v) for i, v in y.items()) not in (0, 2):
                continue
            allowed = [e for e in pairs if len(J.intersection(e)) != 2
                       and sum(y.get(i, 0) for i in e) in (0, 1)]
            if any(not any(j in e for e in allowed) for j in J):
                continue
            assert k == 2 and all(v == 1 for v in y.values())
            survivors.append(tail[0])
            assert tuple(y) not in allowed
assert survivors == list(range(4, 12))
rows = []
for M in (35, 39):
    lower, upper = 2*(M-16)+3, 1+scaled["4"]//(-scaled["2"])
    assert M % 2 and lower > upper
    rows.append(dict(M=M, lower=lower, upper=upper))
result = dict(scaled_pair_gram=scaled, permissible_second_positive_sites=survivors, rows=rows)
assert json.loads((Path(__file__).resolve().parents[1]/"certificate.json").read_text()) == result
print("PASS:", result)
