#!/usr/bin/env python3
"""Exact finite optimum for the cardinality in the general bounded selector."""
from itertools import combinations
from math import comb
import json
import random


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def best_score(v, required):
    # Among unordered pairs of fixed cardinality, take the largest scores.
    scores = sorted((dot(x,y) for x,y in combinations(v,2)), reverse=True)
    return sum(scores[:required])


def require(ok, *data):
    if not ok:
        raise ValueError(data)


rng = random.Random(20261213)
counts = {"random_fixtures": 0, "structured_fixtures": 0, "negative_controls": 0}
for d in range(11):
    O = (0,)*d
    shifted_basis = [tuple((2*d if i == j else 0)-1 for j in range(d)) for i in range(d)]
    near_simplex = shifted_basis + [(-1,)*d]
    orthoplex = [tuple(a if i == j else 0 for j in range(d))
                 for i in range(d) for a in (-1,1)]
    for k in (2,3,4,8,12):
        n = d+k
        target = comb(k,2)
        for _ in range(32):
            v = [tuple(rng.randint(-4,4) for _ in range(d)) for _ in range(n)]
            require(best_score(v,target) >= 0, d, k, v)
            counts["random_fixtures"] += 1
        structured = (near_simplex + [O]*n, orthoplex + [O]*n,
                      list(reversed(orthoplex)) + [O]*n, [O]*n,
                      (near_simplex*n), (orthoplex*n)+[O]*n)
        for v in structured:
            require(best_score(v[:n],target) >= 0, d, k, v[:n])
            counts["structured_fixtures"] += 1
    if d >= 1:
        # Giving away only d-1 vertices would require a nonnegative edge
        # among these d+1 vectors. All of their edge scores are negative.
        require(len(near_simplex) == d+1 and best_score(near_simplex,1) < 0,
                d, near_simplex)
        counts["negative_controls"] += 1
print(json.dumps({"counts": counts, "dimensions": [0,10],
                  "n_minus_dimension": [2,3,4,8,12],
                  "random_integer_coordinates": [-4,4],
                  "negative_control": "d+1_pairwise_negative_vectors_rule_out_d_minus_one_loss",
                  "scope": "Finite arithmetic only; vector labels may coincide."},
                 indent=2, sort_keys=True))
