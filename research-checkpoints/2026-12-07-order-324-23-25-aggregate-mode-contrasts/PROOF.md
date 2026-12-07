# Aggregate two-dimensional bounds after mode saturation

Let M be the signless Laplacian minus nine times identity. Suppose that one side of size a contains exactly p sites of degree greater than nine, so their positive diagonal block consumes the entire positive index. Let D be the sum of their degrees d. Eliminate that block. The remaining form is negative semidefinite, and test it on the sums of the remaining a−p coordinate vectors on the first side and all b coordinate vectors on the opposite side.

For the negated form, the first diagonal value is 9(a−p)−(N−D), and the second is 9b−N plus the sum of d²/(d−9) over eliminated sites. The latter terms are the rank-one Schur corrections. The magnitude of the cross term is N−D, since those rank-one corrections do not modify any first-side row. Both diagonal values must be nonnegative and their product must be at least (N−D)². Integer scale 420 is sufficient to check all the reciprocal factors. Apply this condition in both orientations of an exact degree histogram.

## Aggregate bound after a twin pivot

For p=1, suppose q>0 sites of degree nine on the size-a side have their common nine-site neighborhood. For any y in the common neighborhood let e be its degree. Pick one degree-nine twin x, eliminate the two-site principal block on x and y (it has one positive direction), and omit all other degree-nine twins from the remaining restriction. The remainder is negative semidefinite.

The negative aggregate diagonal on the a−q remaining first-side sites is 9a−N. On the opposite side's b−1 remaining coordinates it is 9(b−1)−(N−e)+64(9−e) = 9b−N+63(9−e). The rank-one term here comes from the eight remaining neighbors of x. The cross incidence sum is originally N−9q minus e−q when deleting y, and then minus the template rectangle of size 8(e−q); this simplifies to N−9e. Again the two aggregate diagonal values must be nonnegative and their product must be at least the square of the cross sum. This condition must hold for the degree of every chosen common neighbor. It uses the original degrees and counts, even when the histogram search separately reserves leaves, because it is an independent principal test on the unabridged host.

The verifier applies these tests within the exact degree histogram search. It reports exclusions as further necessary conditions, not nonexistence of the full spectral row.
