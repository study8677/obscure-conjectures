#!/usr/bin/env python3
"""Exact finite regressions for the acute polar cone with two heavy rays."""
from itertools import combinations, combinations_with_replacement, product
from math import gcd
import json


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def require(check, *data):
    if not check:
        raise ValueError(data)


rays = [v for v in product(range(-3, 4), repeat=2) if gcd(*v) == 1]
grid = list(product(range(-4, 5), repeat=2))
normal_pairs = 0
point_checks = 0
pair_checks = 0
for a, b in combinations(rays, 2):
    det = a[0] * b[1] - a[1] * b[0]
    if det == 0 or dot(a, b) > 0:
        continue
    normal_pairs += 1
    s = 1 if det > 0 else -1
    d = abs(det)
    r = (s * a[1], -s * a[0])
    q = (-s * b[1], s * b[0])
    require(dot(a, r) == dot(b, q) == 0, a, b, r, q)
    require(dot(b, r) == dot(a, q) == -d and dot(r, q) == -dot(a, b) >= 0,
            a, b, r, q)
    feasible = [u for u in grid if dot(a, u) <= 0 and dot(b, u) <= 0]
    for u in feasible:
        x, y = -dot(b, u), -dot(a, u)
        require(min(x, y) >= 0 and all(d * u[j] == x * r[j] + y * q[j] for j in range(2)),
                a, b, u)
        point_checks += 1
    for u, v in combinations_with_replacement(feasible, 2):
        require(dot(u, v) >= 0, a, b, u, v)
        pair_checks += 1

# Opposite normals leave the whole line, not an acute cone.
u, v = (0, 1), (0, -1)
require(all(dot(a, b) == 0 for a in ((1, 0), (-1, 0)) for b in (u, v)))
require(dot(u, v) == -1)
# Independent normals with positive dot can also leave an obtuse polar.
a, b = (1, 0), (1, 1)
u, v = (0, -1), (-1, 1)
require(dot(a, b) > 0 and all(dot(x, y) <= 0 for x in (a, b) for y in (u, v)))
require(dot(u, v) == -1)
print(json.dumps({"normal_coordinate_bound": 3, "finite_grid_bound": 4,
                  "admissible_normal_pairs": normal_pairs,
                  "reconstruction_checks": point_checks,
                  "polar_pair_checks_including_repetition": pair_checks,
                  "negative_controls": ["opposite_normals", "positive_dot_normals"]},
                 indent=2, sort_keys=True))
