# A359009: two digon orbits whenever 4 divides n

For every positive multiple n of four, **T(n,2)=kn with k≥2**.
One digon touches the polygon center and another does not, so
rotation gives two disjoint orbits of size n. For n=4 the
second orbit comes from a crescent bounded by the circumcircle
and a side circle. This proves a lower bound, not an exact count.

- [Proof, source, and formal scope](PROOF.md)
- [Main Lean declaration](lean/AllOrderDigonSquareDigon.lean)
- [General n≥8 construction](lean/AllOrderDigonAdjacentModel.lean)
- [Clean build and exact independent regressions](VERIFICATION.md)
- [Independent Codex review status](codex_review.md)
- [All-order rotation orbit theorem](../oeis-a359009-digon-rotation-orbits/README.md)
