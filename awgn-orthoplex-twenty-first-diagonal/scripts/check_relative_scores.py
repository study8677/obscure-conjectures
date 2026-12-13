#!/usr/bin/env python3
"""Exact relative-error tests, including a wrong-denominator control."""
import itertools
import json
from fractions import Fraction as Q


def check(ok):
    if not ok:
        raise ValueError("relative-score fixture failed")


count = half = composed = 0
for cap, deficit, eps, step in itertools.product(
        (Q(0), Q(1), Q(7)), (Q(0), Q(1,7), Q(2), Q(10**40)),
        (Q(0), Q(1,8), Q(1,2), Q(1)), (Q(-1), Q(-1,3), Q(0), Q(1,2), Q(1))):
    raw = cap - deficit
    local = raw + step*eps*deficit
    check(abs(local-raw) <= eps*deficit and local <= cap)
    count += 1
    if eps <= Q(1,2):
        floor = local-Q(3,7)
        check(deficit <= 2*(cap-local))
        check(abs(local-raw) <= eps*2*(cap-floor))
        half += 1
    for f, z in itertools.product((Q(0),Q(2,5),Q(1)), (Q(-1),Q(0),Q(1))):
        final=local+z*f*deficit
        check(abs(final-raw)<=(eps+f)*deficit)
        composed += 1
raw, cap, e, f = Q(0),Q(2),Q(1,2),Q(1,2)
mid=raw-e*(cap-raw)
wrong_final=mid-f*(cap-mid)
check(abs(wrong_final-raw)>(e+f)*(cap-raw))
print(json.dumps(dict(
    cap_cases=count, half_error_cases=half, shared_deficit_composition_cases=composed,
    negative_control="recomputing the second deficit from the intermediate score fails simple addition",
    scope="finite rational scalar comparison only, not geometric projection or convergence"
),sort_keys=True,indent=2))
