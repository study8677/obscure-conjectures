import ast
import gzip
import json
import sys
from collections import Counter
from pathlib import Path

from leaf_q123 import cases
from bipart_mask_lp import system as bipart
from small_q4_cap17_o14_o2 import input as bases, system

def duals(name, systems):
    raw = gzip.decompress(Path(name).read_bytes()).decode() if name.endswith(".gz") else Path(name).read_text()
    data = [json.loads(l) for l in raw.splitlines()]
    expected = 7 if 'small' in name else 44
    assert len(data) == expected
    n = 0
    for n, (rows, b, e, m, _) in enumerate(systems, 1):
        k, idx = data[n - 1]
        Y = dict(idx)
        assert k == n - 1 and len(Y) == len(idx)
        assert all(0 <= i < len(b) and (i < e or v >= 0) for i, v in Y.items())
        assert sum(v * b[i] for i, v in Y.items()) < 0
        assert all(sum(v * rows[i][j] for i, v in Y.items()) >= 0 for j in range(m))
    assert n == expected
    print(f'{n} exact separating forms replayed')

rows = Path(sys.argv[1]).read_text().splitlines()
if len(sys.argv) == 5:
    full = Path(sys.argv[4]).read_text().splitlines()[1:]
    assert len(full) == 522
    assert rows == [l for l in full if 1 <= dict(ast.literal_eval(l)[1]).get(20, 0) <= 3]
C = Counter()
for line in rows:
    _, h, l = ast.literal_eval(line)
    h, l = dict(h), dict(l)
    q = h.get(20, 0)
    assert sum(h.values()) == 122 and sum(l.values()) == 172
    assert sum(k * v for k, v in h.items()) == sum(k * v for k, v in l.items()) == 1976
    C[q] += 1
    assert max(l) <= (15 if q == 3 else 17)
    assert l.get(15, 0) <= 14 and l.get(17, 0) <= 2
    assert l.get(15, 0) + l.get(17, 0) <= {1:16, 2:16, 3:8}[q]
    assert h.get(18,0) <= {1:38,2:34,3:25}[q]
assert C == {1:114, 2:10, 3:56}
duals(sys.argv[2], (system(R) for _, R in bases()))
duals(sys.argv[3], (bipart(R, p, 17 if q <= 2 else 15, 16 if q <= 2 else 8)
                   for q, _, R, p in cases()))
print('180 positive-q tables checked')
