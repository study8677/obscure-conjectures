# Rotation orbits of the digons in OEIS A359009

For every regular polygon of order **n ≥ 3**, the digons of its
diameter-circle arrangement occur in free rotation orbits of size
**n**. In particular, **n divides T(n,2)** in [OEIS A359009](https://oeis.org/A359009).
The theorem does not assert that the number of such orbits is at
least two when 4 divides n, or give the exact number in any order.

- [Proof, original source, and scope](PROOF.md)
- [Lean statement](lean/AllOrderDigonPolygonCount.lean)
- [Verification, independent regressions, and certificates](VERIFICATION.md)
- [Independent review status](codex_review.md)

This is separate from the [even-order counterexample](../oeis-a359009-even-digon-disproof/README.md)
and the [least odd-order result](../oeis-a359009-first-odd-digons/README.md).
