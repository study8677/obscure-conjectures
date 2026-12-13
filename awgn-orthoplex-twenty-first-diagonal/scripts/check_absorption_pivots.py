#!/usr/bin/env python3
"""Exact checks of global inherited/centered rows and half-mass bounds."""
import itertools
import json
from fractions import Fraction as F

count = {"fixtures": 0, "inherited_rows": 0, "centered_rows": 0, "point_bounds": 0}
for m in range(2, 6):
    # Last child is untouched; each child owns two unevenly weighted points.
    for ratios in itertools.product((1, 2, 5), repeat=m):
        lengths = tuple((i + 2) ** 2 for i in range(m))
        ell = tuple(F(r) for r in ratios)
        J = 1 / sum(e / l for e, l in zip(ell, lengths))
        lam = tuple(J * e / l for e, l in zip(ell, lengths))
        if sum(lam) != 1:
            raise AssertionError
        owner = tuple(i for i in range(m + 1) for _ in range(2))
        weights = tuple(w for i in range(m + 1) for w in (F(1, i + 3), 1 - F(1, i + 3)))
        blend = tuple(w * lam[j] if j < m else w for w, j in zip(weights, owner))
        # Two global perturbations satisfy the positive retune envelope.
        for sign in (-1, 1):
            wnew = tuple(w + (sign if i % 2 else -sign) * min(blend[i ^ 1], w) / 3
                         if owner[i] < m else w for i, w in enumerate(blend))
            pts = tuple(F((i * i + 13 * i) % 19) for i in range(len(owner)))
            moment = lambda row: sum(v * p for v, p in zip(row, pts))
            for j in range(m + 1):
                b = weights[2 * j] / 2
                raw = tuple(b * (1 if i == 2 * j else -1 if i == 2 * j + 1 else 0)
                            for i in range(len(owner)))
                scale = lam[j] if j < m else F(1)
                cap = F(j + 17)
                row = tuple(scale * x for x in raw)
                if sum(row) or moment(row) / (scale * cap) != moment(raw) / cap:
                    raise AssertionError("inherited mass or normalized moment")
                if any(abs(x) > 2 * w for x, w in zip(row, wnew)):
                    raise AssertionError("inherited point bound")
                count["inherited_rows"] += 1
                count["point_bounds"] += len(row)
            for j in range(1, m):
                row = tuple(w * (int(k == j) - lam[j]) if k < m else F(0)
                            for w, k in zip(blend, owner))
                baseline_mean = sum(w * p for w, p, k in zip(blend, pts, owner) if k < m)
                child_mean = sum(w * p for w, p, k in zip(weights, pts, owner) if k == j)
                if sum(row) or moment(row) != lam[j] * (child_mean - baseline_mean):
                    raise AssertionError("centered mass or moment")
                if any(abs(x) > 2 * w for x, w in zip(row, wnew)):
                    raise AssertionError("centered point bound")
                count["centered_rows"] += 1
                count["point_bounds"] += len(row)
            count["fixtures"] += 1
print(json.dumps({"scope": "Rational arithmetic for global owner masks, zero mass, moments and bounds; no asymptotic limit, orthogonality, or retuning existence checked.", **count}, sort_keys=True))
