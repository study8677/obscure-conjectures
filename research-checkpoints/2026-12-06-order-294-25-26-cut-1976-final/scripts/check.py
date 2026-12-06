import ast
import gzip
import json
from collections import Counter
from pathlib import Path
import sys

from small_q9_full import input as bases, system

lines = Path(sys.argv[1]).read_text().splitlines()
if len(sys.argv) == 4:
    full = Path(sys.argv[3]).read_text().splitlines()[1:]
    assert len(full) == 522
    assert all(dict(ast.literal_eval(l)[1]).get(20, 0) in (0, 1, 2, 3, 5, 6, 7, 9) for l in full)
    assert lines == [l for l in full if dict(ast.literal_eval(l)[1]).get(20, 0) >= 5]
D = Counter()
for line in lines:
    _, H, L = ast.literal_eval(line)
    h, l = dict(H), dict(L)
    q, g, b = h[20], h.get(14, 0), h.get(18, 0)
    D[q] += 1
    assert sum(h.values()) == 122 and sum(l.values()) == 172
    assert sum(k*v for k,v in H) == sum(k*v for k,v in L) == 1976
    assert b == 12 + g - 2*q and h[16] == 110 - 2*g + q
    assert b <= {5:9,6:5,7:8,9:2}[q] and g <= {5:7,6:5,7:10,9:8}[q]
    assert max(l) <= {5:15,6:13,7:15,9:15}[q]
    assert l.get(15,0) <= {5:7,6:0,7:2,9:1}[q]
assert D == {5:66,6:17,7:5,9:1}
cert = dict(json.loads(s) for s in gzip.decompress(Path(sys.argv[2]).read_bytes()).decode().splitlines())
count = 0
n = 0
for n, (_, R, p) in enumerate(bases(), 1):
    degrees = [sum(r[j] for r in R) for j in range(len(R[0]))]
    k = Counter(28 - sum(a*b for a, b in zip(r, degrees)) for r in R)
    fits = any(k[20] <= q and k[18] <= b and k[14] <= g
               for q, b, g in ((5,9,7),(6,5,5),(7,8,10),(9,2,8)))
    if not fits:
        continue
    assert not p
    A, b, e, m, _ = system(R)
    v = cert.pop(n-1)
    y = dict(v)
    assert len(y)==len(v)
    assert all(type(i) is int and type(x) is int and 0<=i<len(b) and (i<e or x>=0) for i,x in y.items())
    assert sum(b[i]*x for i,x in y.items()) < 0
    assert all(sum(A[i][j]*x for i,x in y.items()) >= 0 for j in range(m))
    count += 1
assert n == 32 and count == 16 and not cert
print(f'89 degree tables and {n} bases screened; {count} exact separating forms verified')
