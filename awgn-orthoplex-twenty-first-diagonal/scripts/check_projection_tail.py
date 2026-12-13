#!/usr/bin/env python3
"""Exact finite relative-score replay with known coordinate-owned axes."""
import itertools
import json
from fractions import Fraction as F

stats = {"fixtures": 0, "support_pairs": 0, "axis_tests": 0, "cross_deficits": 0}
dot = lambda a, b: sum(x * y for x, y in zip(a, b))
for n in range(2, 6):
    for modulus in (4, 8, 16, 32, 64):
        s = F(1, modulus)
        K, c, upper = F(3), F(1), F(4)
        raw = tuple(tuple(F(0) if i == j else s * F(((3 * i + j) % 5) - 2, 5)
                          for j in range(n)) + (F((i % 3) - 1, 3),) for i in range(n))
        deficit = [[F(0) if i == j else K - dot(raw[i], raw[j]) for j in range(n)]
                   for i in range(n)]
        # Fixed M=2 is an honest uniform upper profile. Only fixtures
        # where all actual Gram row charges are small are used below.
        profile = F(2)
        for i, j in itertools.product(range(n), repeat=2):
            if deficit[i][j] < 0 or abs(raw[j][i]) > c * s * deficit[i][j]:
                raise AssertionError("invalid fixture: raw cross or signed axis bound")
            if dot(raw[i], raw[i]) > profile * profile:
                raise AssertionError("invalid fixture: source profile")
            stats["cross_deficits"] += 1
        def packet(support):
            m = len(support)
            if 2 * m * c * upper * s * s * profile * profile > 1:
                return None
            if any(sum(deficit[i][j] for j in support) > upper * profile * profile for i in support):
                return None
            center = tuple(sum(raw[i][k] / m for i in support) for k in range(n + 1))
            local = tuple(F(0) if k in support else center[k] for k in range(n + 1))
            sq = m * (s * profile) ** 2
            first = 2 * c * upper * c * sq
            cost = 2 * c * upper * (c + 1) * sq
            return center, local, first, cost
        for tags in itertools.product(range(3), repeat=n):
            left = [i for i in range(n) if tags[i] == 0]
            right = [i for i in range(n) if tags[i] == 1]
            if not left or not right:
                continue
            a, b = packet(left), packet(right)
            if a is None or b is None or a[2] > 1:
                continue
            ca, la, ea, _ = a
            cb, lb, _, cost = b
            r, l = dot(ca, cb), dot(la, lb)
            if r > K or abs(l - r) > (ea + len(right) * cost) * (K - r):
                raise AssertionError("pair tail relative estimate")
            stats["support_pairs"] += 1
            for j in range(n):
                if j in left:
                    if la[j]:
                        raise AssertionError("owned axis not perpendicular")
                else:
                    rr, ll = dot(ca, raw[j]), dot(la, raw[j])
                    if abs(ll - rr) > ea * (K - rr):
                        raise AssertionError("raw/local exterior estimate")
                    if abs(la[j]) > (c + 1) * s * (K - rr):
                        raise AssertionError("exterior axis estimate")
                stats["axis_tests"] += 1
        stats["fixtures"] += 1
print(json.dumps({"scope": "Exact rational examples of owned coordinate axes, raw caps, two-support relative scores and exterior signed axes; no complete AWGN theorem or limits checked.", **stats}, sort_keys=True))
