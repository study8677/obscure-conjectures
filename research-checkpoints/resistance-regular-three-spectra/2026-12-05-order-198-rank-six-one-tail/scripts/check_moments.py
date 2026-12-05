"""Verify integer dual witnesses against the shifted frame moment equations."""
import json
import sys
from itertools import combinations_with_replacement, zip_longest

N = 6
def check(raw, cert):
    g = tuple(tuple(raw[i:i+N]) for i in range(0, N*N, N))
    det_g, cut, low, high = raw[N*N:N*N+4]
    assert det_g >= 63 and cut == 1
    off = N*N+4
    v = g + tuple(tuple(raw[i:i+N]) for i in range(off, len(raw), N))
    types = [0] + [1]*5 + [0]*low + [1]*high
    assert len(v) == len(types) and all(len(w) == N for w in v)
    copies = [1]+[3]*5+[0]*(low+high)
    rows = [(tuple(w[i]*w[j] for w in v), 120*g[i][j])
            for i,j in combinations_with_replacement(range(N),2)]
    rows += [(tuple(w[i] for w in v), 0) for i in range(N)]
    rows += [(tuple(1-t for t in types),90),(tuple(types),108)]
    column = [0]*len(v)
    bound = 0
    used = set()
    for i,c in cert:
        assert type(i) is int and 0 <= i < len(rows) and i not in used
        assert type(c) is int
        used.add(i)
        row,rhs = rows[i]
        bound += c*(rhs-sum(x*y for x,y in zip(row,copies)))
        for j,x in enumerate(row): column[j] += c*x
    assert bound < 0 and min(column) >= 0

with open(sys.argv[1]) as certs:
    count = 0
    for i,(row,cert) in enumerate(zip_longest(sys.stdin,certs)):
        assert row is not None and cert is not None
        index,witness = json.loads(cert)
        assert index == i
        check(list(map(int,row.split())),witness)
        count += 1
assert count == 427
print(f"{count} signed integer moment certificates verified")
