# A trace charge for the minimum-cost E6 component

Use the [16-high exclusion and parity cube](../2026-12-07-order-325-minimum-e6-cap12/PROOF.md):
at squared common projection cost 4/3 the component is a subset
of the sixteen even-parity sign roots in five coordinates,
and orders above twelve are already impossible. The roots have
the representation g_e=(3/4)p+e/2 with ||p||²=4/3 and p
perpendicular to the five sign axes. Their adjacency is Hamming
distance two. Each retained high must have even induced degree
and at least six induced neighbors. Orders below seven cannot
satisfy the latter; order seven would have the full clique Gram
I+J of rank seven, too high for E6.

The exact replay enumerates the admissible subsets at sizes 8–12.
It reduces them under certified pair sign flips and permutations
of the five sign coordinates; these fix p and preserve the root
set. At size eight there are ten admissible selections in one
orbit, and at size ten there are sixteen in one orbit. Both
orbits have deficient rank by the exhaustive six-root basis test.
Sizes nine and eleven have no admissible selections. Size twelve
has one orbit of sixty selections, of rank six. Thus a
minimum-cost E6 component necessarily has twelve highs.

For the retained representative choose six independent roots
and enumerate all bit evaluations on them. Solve for the affine
evaluation c+Σ b_i e_i, which gives s=y·p=4c/3 and angular
coordinates 2b_i. The squared norm is q=(3/4)s²+4Σb_i².
Checking the retained evaluations and q≤3 gives twenty projected
patterns. Exact arithmetic verifies q≥2s except for y=p, whose
deficit 2s−q is 4/3. There can be at most five lifts of p. Indeed
for N lifts the residual sum has squared norm at most
N(5/3)−N(N−1)/3; therefore N≤6 and equality would force zero
sum. The residual charge of each is −1/3, ruling out equality.

The total low s is (4/3)M−12. Adding the high trace 24 gives
compressed frame trace at least 2(4/3)M−20/3. Compare with
54+(M−14)t+(M−9)(4/3)M/325 to obtain fractional middle trace
at least 62/45 in 32/33 and 578/375 in 36/37. The whole rows
are not excluded by this result.
