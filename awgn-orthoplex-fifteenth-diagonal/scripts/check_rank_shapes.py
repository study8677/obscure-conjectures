#!/usr/bin/env python3
"""Exact rational sample Gram ranks for the all-singular gap-fifteen shapes."""
from fractions import Fraction as Q


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for k in range(minimum, n + 1):
        for tail in partitions(n-k, k):
            yield (k,)+tail


def rank(matrix):
    a = [row[:] for row in matrix]
    m = len(a)
    k = 0
    for j in range(m):
        p = next((i for i in range(k, m) if a[i][j]), None)
        if p is None:
            continue
        a[k], a[p] = a[p], a[k]
        row = a[k]
        for i in range(k+1, m):
            if a[i][j]:
                c = a[i][j]/row[j]
                a[i][j:] = [x-c*y for x,y in zip(a[i][j:], row[j:])]
        k += 1
    return k


tests = blocks = 0
for n_minus_gap in (3, 4, 7, 13):
    k = n_minus_gap
    for d in (5, 6, 7):
        for extra in partitions(15-2*d):
            sizes = [2+x for x in extra] + [2]*(k+d-len(extra))
            labels = [j for j, size in enumerate(sizes) for _ in range(size)]
            assert len(labels) == 2*k+15
            G = [[Q(1) if i == j else
                  -Q(1, sizes[block]-1) if block == labels[j] else Q(0)
                  for j in range(len(labels))] for i, block in enumerate(labels)]
            assert all(sum(row) == 0 for row in G)
            assert rank(G) == (k+15)-d
            tests += 1
            blocks += len(sizes)
assert tests == 44
print(f"PASS: {tests} exact rational Gram ranks, {blocks} regular-simplex blocks")
