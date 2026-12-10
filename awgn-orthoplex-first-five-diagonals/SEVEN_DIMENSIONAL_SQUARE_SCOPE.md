# Seven-dimensional lower bound on square scales

Lean now proves the uniform geometric lower bound
`seven_dimensional_uniform_square_lower`: for every positive epsilon,
for every sufficiently large positive real parameter T, and for every
ten-unit-vector code in seven dimensions, the ordered exponential
energy at scale T*T is at least 24 minus epsilon.

The proof covers degenerate three-heavy geometries, orders the heavy
indices after compact extraction, constructs an exact orthogonal map
taking the limiting axes to the coordinate axes, enumerates the five
antipodal pair origins in the saturated rank case, and uses the existing
first and second rank cases. It treats the finite and heavy centroids
separately without imposing a common divergence rate. The actual physical
point pairs are selected in the original energy, not in a relaxation.

The separate arbitrary-gap upper bound was already verified. What is
not included in this checkpoint is the square-root or equivalent
approximation bridge for an arbitrary positive real scale, a fully
internal Lean proof of the paper's probability transfer, or a proof of
Conjecture 1 at all dimensions and parameters. There is no independent
Codex verdict. The package is a research checkpoint, not a GitHub release.

`python3 scripts/verify_seven_dimensional_dispatch.py` checks 60 rational
orthonormal five-axis frames through all 300 reflection stages, with dot
products preserved; it verifies all 32 Boolean heavy masks and corresponding
paired-site index permutations. Earlier included scripts test the physical
receiver estimates, signs and exact score bounds. These are finite checks,
not proofs of the limiting theorem.
