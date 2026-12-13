#!/usr/bin/env python3
"""Finite rational regression of the rank-one block-pair selection."""
import itertools
import json
import math
from fractions import Fraction as F


def require(check, *where):
    if not check:
        raise ValueError(where)


def selected(values):
    pos = [i for i, x in enumerate(values) if x >= 0]
    neg = [i for i, x in enumerate(values) if x < 0]
    if not pos or not neg:
        return list(itertools.combinations(range(1, len(values)), 2))
    p = max(pos, key=lambda i: values[i])
    q = min(neg, key=lambda i: values[i])
    cross = [(i, j) for i in pos if i != p for j in neg if j != q]
    return list(itertools.combinations(pos, 2)) + list(itertools.combinations(neg, 2)) + cross


counts = {"vectors": 0, "pair_checks": 0, "perturbed_cases": 0}
cases = [(1, 0, F(0)), (3, F(1, 8), F(1, 10)), (9, F(1, 2), F(2, 3))]
for n in range(3, 9):
    for ordered in itertools.combinations_with_replacement(range(-3, 4), n):
        for values in (ordered, ordered[::-1]):
            counts["vectors"] += 1
            pairs = [tuple(sorted(pair)) for pair in selected(values)]
            require(len(set(pairs)) == len(pairs) == (n - 1) * (n - 2) // 2, values)
            products = [values[i] * values[j] for i, j in pairs]
            require(sum(products) >= 0, values, pairs, products)
            counts["pair_checks"] += len(pairs)
            for scale, eta, zeta in cases:
                denom = math.lcm(eta.denominator, zeta.denominator)
                eta_num = eta.numerator * (denom // eta.denominator)
                zeta_num = zeta.numerator * (denom // zeta.denominator)
                def score_num(q):
                    return scale * (denom * q - eta_num * abs(q)) - zeta_num
                cap_num = max(0, max(score_num(values[i] * values[j])
                                     for i, j in itertools.combinations(range(n), 2)))
                # Each score/cap has denominator denom. The error bound
                # additionally multiplies by eta, so use denom**2.
                error_num = 2 * eta_num * (cap_num + zeta_num) + zeta_num * denom
                require(all(scale * abs(q) * denom <= 2 * (cap_num + zeta_num) for q in products),
                        values, scale, eta, zeta)
                actual_total_num = sum(map(score_num, products)) * denom
                require(actual_total_num >= -len(products) * error_num,
                        values, actual_total_num, error_num)
                counts["perturbed_cases"] += 1

# Removing one vertex irrespective of signs need not work.
balanced = (-1, -1, 1, 1)
require(all(sum(balanced[i] * balanced[j] for i, j in itertools.combinations(
    [i for i in range(4) if i != removed], 2)) == -1 for removed in range(4)))
# A pair joining the opposite-sign maxima can have absolute product far above
# the cap inferred from same-sign pairs.
extreme = (-100, -1, 1, 100)
require(tuple(sorted((0, 3))) not in {tuple(sorted(p)) for p in selected(extreme)})
require(abs(extreme[0] * extreme[3]) > 2 * 100)

print(json.dumps({"counts": counts, "input_lengths": [3, 8], "integer_alphabet": [-3, 3],
                  "orders": ["nondecreasing", "nonincreasing"],
                  "scale_eta_zeta": [[str(v) for v in triple] for triple in cases],
                  "negative_controls": ["discard_one_vertex_in_mixed_signs",
                                        "retain_pair_of_opposite_sign_maxima"]},
                 indent=2, sort_keys=True))
