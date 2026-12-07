# Three-vector residual obstruction in the order-325 mixed family

This applies to the degree-36/37 row and exactly one non-star complete
bipartite base, with cocktail components and possibly ordinary stars.
The [preceding checkpoint](../2026-12-07-order-325-bit-conditioned-overlap/PROOF.md)
proves which low types must be present or absent in each of the 28
remaining profiles.

For a low vector v of type i, its norm squared is 3 and its projection
onto the high-component slots has squared norm q_i. Its exterior
component has inner product x_i with the exterior common direction
P_ext of squared norm R>0. Remove (x_i/R)P_ext from the exterior
component, leaving a vector r_i with squared norm

    a_i = 3 - q_i - x_i²/R.

For two distinct lows of types i,j, regenerate all possible inner
products z of their high-component projections by aligning their slot
layouts and enumerating the local overlaps or Hamming distances.
Let b be their low Gram bit (0 or 1). Then their residual dot is

    r_i · r_j = b - z - x_i x_j/R.

The checker keeps all such values satisfying its two-vector Cauchy
bound. It does not require any given choices on the three pairs to
come from a single simultaneous realization: allowing them to be
independent only enlarges the search space.

For three distinct lows with squared norms a,b,c and residual pair
dots x,y,z for pairs (1,2),(1,3),(2,3), their Gram determinant is

    abc + 2xyz - az² - by² - cx².

It must be nonnegative. For example, if a>0, project residuals 2
and 3 orthogonally off residual 1 and apply Cauchy; multiplying out
gives a times the displayed determinant nonnegative. If a=0 then
x=y=0 and the determinant is zero. If every product of the three
admissible pair-dot sets has negative determinant, at least one of
the specified lows cannot occur. Repeated **types** in a triple
refer to distinct vertices of the same type, not re-use of one
vertex. Pairwise-impossible triples are not counted.

The verifier rebuilds the type indexing and checks all 12,406
forbidden type multisets, including 12,035 with distinct types. It
then combines them with the separately replayed required-presence
certificates. In particular:

- Profile `1,18,18,20,20,23,23` requires all of types 25, 37 and 51.
  They form a forbidden triple.
- Profile `1,18,20,20,20,22,22` requires all of types 23, 27 and 46.
  They form a forbidden triple.

These two entire component profiles are impossible. The count in
this mixed family drops from 28 to 26. The whole degree row and the
conjecture remain open.
