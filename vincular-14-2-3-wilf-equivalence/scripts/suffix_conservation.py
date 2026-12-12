#!/usr/bin/env python3
"""Exact suffix fibers and a finite check of the remaining terminal balances."""
from collections import Counter, defaultdict
from itertools import chain
from sys import argv
from compositions import children, grow
from conservation_rows import all_compositions, cuts, D

def labels(b, i):
    for h in range(i):
        for d in range(1, b[h]):
            yield i - h + b[i], h + d + 1

def suffix_balance(pool, terminal_only=False):
    balance = defaultdict(Counter)
    for b, w in pool.items():
        if not b:
            continue
        for i in (range(len(b)-1, len(b)) if terminal_only else range(len(b))):
            s = b[i+1:]
            for x, y in labels(b, i):
                balance[s][x] += w
                balance[s][y] -= w
    return {s: {k:v for k,v in e.items() if v}
            for s,e in balance.items() if any(e.values())}

def prefixes(b, s):
    return Counter({b[:len(b)-len(s)]:1}) if len(b)>len(s) and b[len(b)-len(s):]==s else Counter()

def check_prefix_growth(b, s):
    before = prefixes(b, s)
    actual = Counter()
    for c in children(b):
        actual.update(prefixes(c, s))
    if before:
        assert actual == grow(before), (b, s, actual, grow(before))
    else:
        assert all(len(u) == 1 for u in actual), (b, s, actual)

if __name__ == "__main__":
    depth = int(argv[1]) if len(argv) > 1 else 8
    short = list(all_compositions(8))
    probes = 0
    for b in short:
        for s in all_compositions(5):
            check_prefix_growth(b, s)
            probes += 1
        for i in range(len(b)):
            marker_pairs = tuple(labels(b, i))
            for p in range(1,sum(b)+2):
                a = D(b, p, len(b)-i)
                hist = sum((x <= p-1)-(y <= p-1) for x,y in marker_pairs)
                assert a == hist, (b, i, p, a, hist)
    print(f'{probes} exact prefix/suffix growth checks; {len(short)} direct two-cut populations for the label formula')
    for seed in chain((tuple([1]*k) for k in range(8)), ((k,) for k in range(2,9))):
        pool = Counter({seed:1})
        for j in range(depth+1):
            assert not suffix_balance(pool), (seed,j)
            if j < depth:
                pool = grow(pool)
        print(f'seed={seed}, depth={depth}, states={len(pool)}, histories={sum(pool.values())}, every exact suffix balanced')
    arbitrary = Counter([(1,2,1), (3,2)])
    assert not suffix_balance(arbitrary)
    j = Counter(k for b in arbitrary for k in cuts(b))
    assert j == Counter({(y,x):v for (x,y),v in j.items()})
    assert suffix_balance(grow(arbitrary)) == {(): {2:-1, 4:1}}
    print('positive obstruction: full exact-suffix balance plus cut symmetry does not close under arbitrary growth')
