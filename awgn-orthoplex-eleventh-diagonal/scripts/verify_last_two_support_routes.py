"""Replay the active-support classification for finite exact Gram matrices only.

Uses row reduction rather than the Lean proof's coefficient classification.
It checks all connected/bipartition variants in a 4-node weighted Laplacian
grid (with positive diagonal rescaling and an optional positive diagonal entry), after excluding zero columns/
dependent guards. It does not check arbitrary real Gram matrices, the
moving physical retuning, or the whole tenth diagonal.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json


def solve_kernel(rows):
    """Return a rational kernel basis for a matrix with one or more columns."""
    a = [[F(x) for x in row] for row in rows]
    n = len(a[0])
    pivots = []
    for j in range(n):
        r = len(pivots)
        p = next((i for i in range(r, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        a[r] = [u / a[r][j] for u in a[r]]
        for i, row in enumerate(a):
            if i != r:
                a[i] = [x - row[j] * y for x, y in zip(row, a[r])]
        pivots.append(j)
    out = []
    for j in sorted(set(range(n)) - set(pivots)):
        x = [F(0)] * n
        x[j] = F(1)
        for r, p in enumerate(pivots):
            x[p] = -a[r][j]
        assert all(sum(u * v for u, v in zip(row, x)) == 0 for row in rows)
        out.append(x)
    return out


def support(g, rows):
    return solve_kernel([[r[i] for i in rows] for r in g])


def results():
    count = dict(admissible_matrices=0, full_single_macro=0, opposed_macros=0,
                 independent_four_positive=0, one_macro_one_guard=0, two_macros_one_guard=0)
    edges = tuple(combinations(range(4), 2))
    for grid in product(range(3), repeat=len(edges)):
        lap = [[0] * 4 for _ in range(4)]
        for (i, j), w in zip(edges, grid):
            lap[i][j] = lap[j][i] = -w
            lap[i][i] += w
            lap[j][j] += w
        for anchor in (None, *range(4)):
            grounded = [row[:] for row in lap]
            if anchor is not None:
                grounded[anchor][anchor] += 2
            if any(grounded[i][i] == 0 for i in range(4)):
                continue
            for scales in product((1, 3), repeat=4):
                gram = [[scales[i] * grounded[i][j] * scales[j] for j in range(4)] for i in range(4)]
                if support(gram, (2, 3)) or not support(gram, (0, 1, 2, 3)):
                    continue
                count["admissible_matrices"] += 1

                witnessed = set()
                for k in range(2, 5):
                    for sub in combinations(range(4), k):
                        v = support(gram, sub)
                        for x in v:
                            if not all(y > 0 for y in x):
                                continue
                            assert sum(y > 0 for y in x) == k
                            macro = len(set(sub) & {0, 1})
                            if macro == 0:
                                raise AssertionError("guards must be independent")
                            if k == 4:
                                if not support(gram, (1, 2, 3)):
                                    witnessed.add("independent_four_positive")
                            elif macro == 1:
                                witnessed.add("full_single_macro" if k == 3 else "one_macro_one_guard")
                            else:
                                witnessed.add("two_macros_one_guard" if k == 3 else "opposed_macros")
                assert witnessed
                for w in witnessed:
                    count[w] += 1
    assert all(count.values()), count
    return count


if __name__ == "__main__":
    print(json.dumps(results(), sort_keys=True))
