#!/usr/bin/env python3
"""Exact checks of per-composition conservation and its first obstruction."""
from itertools import combinations
from compositions import children

def all_compositions(cap):
    yield ()
    for n in range(1, cap + 1):
        for k in range(n):
            for s in combinations(range(1, n), k):
                yield tuple(y - x for x, y in zip((0,) + s, s + (n,)))

def cuts(b):
    d = []
    for i, a in enumerate(b):
        d += [(i + j, len(b) - i) for j in range(a)]
    return d + [(len(b), 0)]

def C(b, p, q):
    return sum(x >= p and y >= q for x, y in cuts(b))

def E(b, p, q):
    # independently count earlier cuts; each extra is a second-or-later
    # earlier offset with a prefix-suffix segment having p right maxima.
    i = len(b) - q
    if not 0 <= i < len(b):
        return 0
    s = sum(b[:i])
    extra = 0
    for d in range(b[i]):
        later = s + d
        vals = 0
        for earlier in range(later + 1):
            toskip = earlier
            t = []
            for a in b:
                if toskip >= a:
                    toskip -= a
                else:
                    t.append(a - toskip)
                    toskip = 0
            vals += cuts(tuple(t))[later-earlier][0] == p
        extra += max(0, vals - 1)
    return extra

def D(b, p, q):
    return C(b, p - 1, q + 1) - E(b, p - 1, q) - C(b, 0, p + q)

if __name__ == '__main__':
    ns = n3 = nchildren = 0
    for b in all_compositions(10):
        for q in range(1, len(b) + 2):
            i = len(b) - q
            assert D(b, 1, q) == D(b, 2, q) == 0, (b, q)
            expected = 0
            if i >= 1:
                expected = (b[i-1]-1) * (b[i] == 1) - (b[0] >= 2)
            assert D(b, 3, q) == expected, (b, q, expected)
            n3 += expected != 0
            for r in range(min(sum(b)+2, 6)):
                tail_extra = E(b[1:], r, q)
                predicted = tail_extra + ((b[0] - 1) * cuts(b[1:]).count((r - 1, q)) if b and r > 0 else 0)
                assert E(b, r, q) == predicted, (b, r, q)
            if i >= 1:
                a, c, s = b[i-1], b[i], sum(b[:i-1])
                expected = (c == 1) * ((a-1)*s + a*(a-1)//2) - sum(x-1 for x in b[:i])
            assert sum(D(ch, 3, q) for ch in children(b)) == expected, (b, q, expected)
            nchildren += 1
        ns += 1
    print(f'{ns} compositions over masses 0..10, {nchildren} composition/suffix tests; '
          f'{n3} pointwise nonzero third-row corrections; all recurrences replayed')
