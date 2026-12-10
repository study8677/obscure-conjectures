#!/usr/bin/env python3
"""Exact finite tie-safe selection checks for signed rank-one products."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def verify():
    rng = Random(22713)
    count = 0
    for r in range(3, 12):
        for trial in range(60):
            values = [Q(rng.choice((-4,-4,-2,-1,0,0,1,2,4,4)), 3) for _ in range(r)]
            positive = [i for i,v in enumerate(values) if v >= 0]
            negative = [i for i,v in enumerate(values) if v < 0]
            if positive and negative:
                # Break ties in different directions; remove one index, not one value class.
                p = max(positive, key=lambda i:(values[i], i if trial%2 else -i))
                q = max(negative, key=lambda i:(-values[i], -i if trial%2 else i))
                kept = list(combinations(positive, 2))+list(combinations(negative, 2))
                kept += list(product([i for i in positive if i!=p], [i for i in negative if i!=q]))
                m = max((values[i]*values[j] for group in (positive,negative)
                         for i,j in combinations(group,2)),default=0)
                assert all(abs(values[i]*values[j]) <= m for i,j in kept)
            else:
                kept = list(combinations(range(1, r), 2))
            assert len(kept)==(r-1)*(r-2)//2
            assert len({tuple(sorted(pair)) for pair in kept})==len(kept)
            assert sum(values[i]*values[j] for i,j in kept) >= 0
            count += 1
    print(f"PASS {count} exact tie-safe signed selector fixtures")


if __name__ == "__main__":
    verify()
