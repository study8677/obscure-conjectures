# Three order-225 rank-two exclusions

For each candidate listed here, the first positive root has
multiplicity two. The degree pairs and positive roots are 
(39,42) with (2,35,45), (40,42) with (3,35,45), and (42,43)
with (10,31,45). Their high populations are 173, 148 and 84.

Use the rank-two scaled projector Gram for the smallest root.
Let r be the denominator of (bc/225), where b,c are the
larger positive roots, and put (S=r(b-a)(c-a)). The entries
are integers and every off-diagonal has residue (-rbc/225)
modulo r. It is the scaled version of the exact codegree formula
in the [preceding rank-three check](../2026-12-05-order-220-rank-three/PROOF.md).

Choose two vertices maximizing the squared area of their two
Gram vectors. They form a basis because the projector has rank
two. The three possible degree splits and every admissible
integer inner product of the basis vectors are enumerated
using the codegree lower bound and positive determinant.
For each degree, the two basis products of any vertex satisfy
the exact quadratic norm identity and both basis coefficients
have absolute value at most one by the maximum-area property.
The script enumerates all pairs by solving the quadratic for
the second product, with an exact integer discriminant test.

As in the rank-three check, the populations must give the two
class sizes, zero sum and frame moment (SG) in basis-product
coordinates. The script tests integer column lattice membership.
If that does not exclude a basis, build the graph of pairwise
compatible degree/code types: two types can coexist only if
some adjacency choice gives an integral bounded codegree and
passes Cauchy–Schwarz for each of the three scaled projectors.
Every support is contained in a maximal clique containing the
basis codes. The same integer test is done on all maximal
supports. The ledgers count all enumerated bases and show no
surviving support. Hence none of these three spectra can occur.
