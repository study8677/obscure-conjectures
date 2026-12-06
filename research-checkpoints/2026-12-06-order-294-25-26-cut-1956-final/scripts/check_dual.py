"""Independently replay integer certificates for the individual frame."""
import ast
import gzip
import hashlib
import json
import sys
from itertools import product
from pathlib import Path
from refinement import frame, hs, layouts

p, digest, cert = map(Path, sys.argv[1:])
s = p.read_bytes()
if p.suffix == ".gz":
    s = gzip.decompress(s)
assert hashlib.sha256(s).hexdigest() == digest.read_text().strip()
rows = s.decode().splitlines()
assert rows[0] == "300 after moment arithmetic; 0 structural exclusions; 276 exact duals; 24 remaining"
assert len(rows) == 25
columns, high = {}, []
for line in rows[1:]:
    i, a, b = ast.literal_eval(line)
    a, b = dict(a), dict(b)
    if a == {14: 60, 18: 62}:
        assert b.keys() <= set(hs)
        h = tuple(b.get(t, 0) for t in hs)
        assert h not in columns
        columns[h] = i
    else:
        g = a.get(14, 0)
        assert a == {14: g, 16: 120 - 2*g, 18: g+2}
        assert max(b) == 25 and 7 <= g <= 17
        assert (120-2*g) % 11 != 0 or not any(
            13*u+12*w == g for u in range(g//13+1)
            for w in range(g//12+1) if w != 1
        )
        high.append(i)
H = sorted(columns)
assert len(H) == 9 and len(high) == 15
data = [json.loads(x) for x in cert.read_text().splitlines()]
seen = set()
for j, layout in enumerate(layouts):
    A, B, E, frames, P = frame(layout)
    for jj, k, m, Y in data:
        assert 0 <= jj < len(layouts) and 0 <= k < len(H) and 1 <= m <= 8
        if jj != j:
            continue
        assert (j, k) not in seen
        seen.add((j, k))
        F = [(a,b) for n,a,b in frames if n <= m]
        C = A + [a for a,b in F]
        d = B + list(H[k]) + [b for a,b in F]
        assert len(C)==len(d) and len({i for i,y in Y})==len(Y)
        assert all(type(i) is int and type(y) is int and
                   0 <= i < len(C) and (i < E or y >= 0) for i,y in Y)
        assert all(sum(y*C[i][p] for i,y in Y) >= 0 for p in range(len(P)))
        assert sum(y*d[i] for i,y in Y) < 0
assert seen == set(product(range(len(layouts)), range(len(H))))
print(f"{len(seen)} exact frame forms exclude all {len(H)} g=60 histograms.")
print(f"Divisibility and component packing exclude the other {len(high)} histograms.")
