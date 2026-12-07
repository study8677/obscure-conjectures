# Anchored residual Gram exclusions

The [three-vector checkpoint](../2026-12-07-order-325-residual-three-vector-obstruction/PROOF.md)
defines the exterior residual vectors, their squared norms, and the
finite set of admissible residual dots for two distinct lows. The
[bit-conditioned checkpoint](../2026-12-07-order-325-bit-conditioned-overlap/PROOF.md)
certifies which low types must appear in each profile. The two preceding
triple checkpoints leave 25 profiles of the particular order-325 mixed
component family under consideration.

Fix a profile and choose one representative vertex of every required
type. To test a prospective additional vertex or pair of vertices, make
a list of their types and the required types. If a tested type is also
required, share one representative where appropriate. The list records
distinct vertices and can request repeated types. Each actual
realization would yield a symmetric positive semidefinite residual Gram
matrix with the prescribed diagonal and every pair dot in the
corresponding finite domain. Allowing all pair domains to vary
independently is a relaxation.

We exhaustively decide whether such a Gram matrix exists for the
certificate lists. Suppose an already chosen leading block has
factorization L D Lᵀ, where L is unit lower triangular and D diagonal
with nonnegative entries. For a new row, try its feasible unconditioned
dot with the j-th old row. Subtract the contribution from already chosen
coordinates, giving a residual dot q at coordinate j. If D_j>0, this
forces the new entry of L at j to be q/D_j, consuming q²/D_j of the
new diagonal. If D_j=0, q must be zero, since the corresponding
Schur-complement diagonal is zero in a PSD matrix. In that case set the
new L entry to zero, as the entire corresponding D term vanishes.
A negative remaining diagonal rules out the choices already made;
otherwise continue. Every choice is computed over exact rationals.
An unresolved budget-limited search is not accepted as an exclusion.

This gives 82 upper bounds on multiplicities and 563 incompatibilities
between two optional types in the presence of the required types. The
checker verifies the lists used for each bound or pair against the
replayed required-type set. Finally it propagates these new bounds
together with the previous forbidden triples and verifies all attached
exact contradiction probes. The final contradiction for
`0,19,19,20,20,23,23` excludes that whole mixed component profile.
This does not exclude the entire degree-36/37 row or settle the conjecture.
