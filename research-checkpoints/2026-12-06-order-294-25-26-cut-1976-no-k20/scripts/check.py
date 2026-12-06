from fractions import Fraction as F
from pathlib import Path
import ast
import sys

certificate = Path(sys.argv[1]).read_text().splitlines()
rows = [ast.literal_eval(line) for line in certificate]
assert len(rows) == 253 and len({i for i, _, _ in rows}) == 253
assert all(dict(a).get(20, 0) == 0 for _, a, _ in rows)
if len(sys.argv) == 3:
    full = [line for line in Path(sys.argv[2]).read_text().splitlines() if line.startswith('(')]
    assert len(full) == 522
    assert [line for line in full if not dict(ast.literal_eval(line)[1]).get(20, 0)] == certificate
for _, h, l in rows:
    a, b = dict(h), dict(l)
    assert sum(a.values()) == 122 and sum(b.values()) == 172
    assert sum(k * v for k, v in h) == sum(k * v for k, v in l) == 1976
    assert max(b) <= 17 and b.get(17, 0) <= 2
    assert b.get(15, 0) + 3 * b.get(17, 0) <= 19 and a.get(14, 0) <= 25
assert 102 + 2 * 4 + 4 * 2 < 122 and 85 + F(7, 2) * 2 < 122
assert 112 + 19 < 132 and 79 + 6 * 2 < 108 and 63 + 8 * 2 < 104
assert 110 > 85 and all((110 - 2 * g) % 11 for g in (13, 24))
print('253 q=0 certificates and stated arithmetic verified')
