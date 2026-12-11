#!/usr/bin/env python3
"""Exhaust only the natural-number labels in the final AWGN callback."""
from itertools import product

SHAPES = {
    7: [(2, 1), (2, 2), (2, 3), (3, 0), (3, 1)],
    8: [(2, 0), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (4, 0)],
    9: [(3, 2), (3, 3), (4, 1)],
}


def excluded(h, q, b):
    # Only unconditional callback exclusions. The profile-restricted
    # opposed/triple/disjoint predicates are not needed in this census.
    return (
        (h == 7 and q == 2 and b <= 3)
        or (h == 7 and q == 3 and b <= 1)
        or (h == 8 and q == 2)
        or (h == 8 and q == 3 and b in (1, 2))
        or (h == 8 and q == 4 and b == 0)
        or (h == q + 6 and b == 2)
        or (h == 9 and q == 3 and b == 3)
        or (h == 9 and q == 4 and b == 1)
    )


def verify():
    initial = final = 0
    for h in range(7, 10):
        # The six-slot budget bounds a,b,d; 2q+b <= h bounds q.
        raw = {
            (q, b)
            for a, b, d in product(range(7), repeat=3)
            for q in range(2, h // 2 + 1)
            if a + b + d == 6 and a + b + q == h and 2 * q + b <= h
        }
        shaped = sorted(
            (q, b)
            for q, b in raw
            if not ((h == 9 and b == 0) or (b == 1 and q + 6 == h)
                    or (b == 0 and q + 5 == h))
        )
        assert shaped == SHAPES[h], (h, shaped)
        assert all(excluded(h, q, b) for q, b in shaped)
        initial += len(raw)
        final += len(shaped)
        print(f"h={h}: {len(raw)} raw; shapes {shaped}; 0 uncovered")
    print(f"PASS: {initial} raw triples, {final} after shape, 0 uncovered")


if __name__ == "__main__":
    verify()
