"""Exact finite checks for coordinate envelopes and the empty-pattern test."""
from itertools import product
from random import Random

def fits(actual, cap):
    return all(x <= y for x, y in zip(actual, cap, strict=True))

def step(patterns, cap):
    return tuple(min(c, max((p[i] for p in patterns), default=0))
                 for i, c in enumerate(cap))

vectors = tuple(product(range(3), repeat=2))
single = witnesses = dead = 0
for bits in range(1 << len(vectors)):
    patterns = tuple(p for i, p in enumerate(vectors) if (bits >> i) & 1)
    for cap in vectors:
        new = step(patterns, cap)
        assert fits(new, cap)
        possible = {x for x in vectors if fits(x, cap)
                    and any(fits(x, p) for p in patterns)}
        for actual in vectors:
            single += 1
            if actual in possible:
                witnesses += 1
                assert fits(actual, new)
        if not patterns:
            dead += 1
            assert not possible

rng = Random(192_21_22_5)
rounds = 0
for _ in range(1000):
    dim = rng.randrange(1, 7)
    actual = tuple(rng.randrange(8) for _ in range(dim))
    cap = tuple(x + rng.randrange(8) for x in actual)
    for _ in range(8):
        witness = tuple(x + rng.randrange(8) for x in actual)
        patterns = [tuple(rng.randrange(15) for _ in range(dim))
                    for _ in range(rng.randrange(7))]
        patterns.insert(rng.randrange(len(patterns) + 1), witness)
        new = step(patterns, cap)
        assert fits(actual, new) and fits(new, cap)
        cap = new
        rounds += 1
assert (single, dead, rounds) == (41472, 9, 8000)
print(f"{single} exhaustive two-coordinate triples; {witnesses} preservation checks")
print(f"{dead} empty-pattern cases; {rounds} additional multi-round checks")
