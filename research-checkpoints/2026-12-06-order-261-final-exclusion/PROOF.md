# The final order-261 row

The [arithmetic/rank-one screen](../2026-12-06-orders-261-265-screens/PROOF.md) and [two order-261 cuts](../2026-12-06-orders-261-264-five-cuts/PROOF.md) leave only degrees 36/37, roots 6,29,39, multiplicities 4,57,199, and 42 highs.

The [class-constrained maximum-volume Gram method](../2026-12-06-order-243-final-exclusion/PROOF.md) gives an all-low maximum-volume basis since the high trace 42·50=2100 is below frame constant 2277. The exact determinant threshold is 22,411. It gives 26,174 initial rank-four Gram bases; necessary codegree, capacity and modular moment conditions leave 21,354. Exact integer moment or compact adjacency separators exclude 21,353. The checker extracts only the remaining basis, ID 18532, and applies the following local certificate.

## Integral-coordinate covers

Write G for the marked Gram basis matrix and v for the four integer inner products of a projected type with the marks. Its basis coordinate vector is G⁻¹v. Group types by these coordinates modulo integral vectors. The fractional part of an inner product between two types depends only on their two residues: replacing one vector by an integral combination of marks changes its inner product with the other by an integer. Inner products of any actual projected pair are integral. The residue compatibility graph therefore covers the supported types by its maximal cliques. The replay enumerates exactly two covers, each of size 142 after lifting back to types. The marked basis permutation (1 2)(3 4) preserves G, degrees and the marks, and swaps the two covers, so either can be mapped to the first.

## Pair-star pruning

For any two distinct vertices of proposed types i,j, a hypothesized adjacency e fixes their common-neighbor count w by the Gram formula. The two exclusive outside neighbor sets then have sizes d_i−e−w and d_j−e−w. Consider a linear functional on the projected coordinates. The common-neighbor sum has a direct lower and upper bound obtained by taking the minimum and maximum over all currently possible common-neighbor types and multiplying by w. Each vertex also has a prescribed total neighbor sum from the least-root eigenvector equation. Subtract the other vertex's contribution if e=1; then subtract the allowed interval for the exclusive neighbor sum. This gives another interval for the common-neighbor sum, independently for each of the two vertices. For exclusive types use those that may be adjacent on one side and nonadjacent on the other; for common types require adjacency possible on both sides. Allow arbitrary repetition of candidate types in each interval, which only enlarges the possibilities.

If these three intervals have empty intersection, the hypothesized pair mode is impossible. The replay uses exact integer coordinate functionals and iterates until no mode is removed. All removed modes are impossible by induction: each next interval was constructed using a superset of actual neighbor possibilities. The test also applies to two distinct vertices with the same type. After pruning, the checker enumerates the 13 maximal compatible type supports containing the marks.

## Final population certificates

Use the [integer population and degree-capacity inequalities](../2026-12-06-order-256-41-42-h52/PROOF.md) for each remaining support: exact moment equalities, presence and population caps, a bound on forced neighbors, and availability of enough possible neighbors. The updated pair modes are the ones used in these inequalities. For each support the replay checks an exact nonnegative integer row combination, nonnegative on all variable columns and strictly negative on the target. These contradictions exclude every support in the first lattice cover and, by the verified symmetry, both covers.

Thus order 261 is excluded. The consecutive lower bound can be updated over any immediately following orders already eliminated; this is not a proof at arbitrary order.
