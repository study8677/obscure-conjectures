# A359009: the even-order digon equality is false

Scott R. Shannon's [OEIS A359009 entry](https://oeis.org/A359009)
conjectures equality of the number of digons and the number of vertices
for regular polygons with \(n>2\) and \(n\equiv2\pmod4\).
The regular **106-gon has at least 212 bounded two-edge faces**, so
the assertion fails. This is a lower bound, not an exact count.

The exact endpoint pairs of the seed crescent are \((0,5)\) and
\((10,74)\), in cyclic numbering modulo 106. Rotate it 106 ways,
and also rotate its reflection in the axis through the midpoint of
side \((0,5)\). The reflected long chord is \((37,101)\).

- [Proof and formal scope](PROOF.md)
- [Replaying the Lean proof and independent exact rational checks](VERIFICATION.md)
- [Independent review status](codex_review.md)

This does not rediscover the [odd 235-gon witness](https://github.com/lefttosolve2/open-math-agents/pull/225166)
or duplicate the separate [first odd order and exact count](../oeis-a359009-first-odd-digons/README.md)
already in this repository. It does not settle the other clauses.
