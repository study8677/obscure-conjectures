# Research checkpoint: resistance-regular graph search, orders 180–186

**Status: partial finite exclusion, not a solution or a release.**
This checkpoint records the elimination of the orders 180 through 186 for
the existence question in [Khan–Haidar, §8](https://arxiv.org/html/2611.21670v1#S8):
does a connected nonregular resistance-regular graph have exactly three
distinct positive Laplacian eigenvalues? Order 187 still has one
unresolved spectrum in the current run. The previously established
bound of 180 and its historical artifacts are not replayed by this
package. Combined with that prerequisite, this run gives a conditional
minimum order of 187.

## Reproduce

Run `bash replay/run.sh` from the checkpoint directory in a disposable
checkout. It needs Bash, a C++17 compiler (`g++`), Python 3 with SymPy,
GNU tar and coreutils, and `zstd`. The replay builds local binaries,
validates the split certificate volume against SHA-256, regenerates the
two arithmetic screens and Gram inputs, and verifies precomputed
certificates with exact integer arithmetic. It does not invoke a numerical
optimizer, Lean, or an independent review service. Expect temporary
generated files in `replay/`. No network access is needed after cloning.

At 180, two independent arithmetic screens agree on 19 spectra. Six
fail the rank-one coordinate ratio check; all 13 higher-rank cases are
covered by exact Gram enumeration and integer certificates. The largest
Gram case had 109,820 basis rows, of which 7,160 survived the capped
projection test and were then excluded. A different case retained 19,969
rows; all were excluded by checked integer separation certificates.
At 184, one final support shape is excluded by the short
[tetrahedral edge-count argument](ORDER_184_TETRAHEDRAL_TAIL.md).
The checker verifies the shape and multiplicities used there, not the
prose proof itself. Across 180–186 the rank-one test rejects 13 spectra
and the remaining 22 Gram cases are covered.

## What the evidence checks

If the positive roots are `x < y < z` and `F` clears the denominator
of `yz/n`, define
`B = F (L² − (y+z)L + yz I) − (F yz/n) J`.
This is `S = F (y−x)(z−x)` times the orthogonal projector for `x`.
Its Gram vectors sum to zero and have second-moment matrix `S I` on
their span. The diagonal depends only on the vertex degree. The
off-diagonal common-neighbor formula fixes a congruence and a lower
bound for every dot product, and the eigen-neighbor equation fixes
the vector sum of the neighbors of each representative.

The generator enumerates a maximum-volume basis in the applicable
degree-class policy and the admissible integer dot coordinates of
additional vector types. If a primitive integer image basis is `Q` and
`TQ=I` with integer `T`, then
`T B Tᵀ = S (Qᵀ Q)⁻¹` is integral. Its determinant divides `Sʳ`,
so every nonzero full principal Gram determinant has squarefree factors
only dividing `S`. This justifies the determinant sieve. The class-based
basis restriction follows by comparing the total squared norm of the
opposite class with `S`, or by a weighted principal-minor sum for the
three-low rank-four restriction. In the latter case, writing `A` for the
low contribution to the frame operator, the sum of principal minors
weighted by their number of low columns equals
`S^(r−1) tr A`. Contributions from at most two low columns are bounded
by twice the total, so the minors with at least three low columns carry
at least `S^(r−1) (tr A−2S)/2`.
For the smallest root 1, the neighbor deficit is the squared norm.
The largest-norm vectors cannot have a negative-dot neighbor; the
common-neighbor formula then tightens dot floors. A repeated type also
has a minimum multiplicity whenever the allowed distinct-neighbor
deficits would otherwise exceed the total. These tightenings are
encoded in the case parameters.

An exclusion is either an exact moment bound, an integer linear
combination proving infeasibility, or a finite partition into compatible
type supports followed by conditional exact exclusions. The certificate
replay checks every covered row and refuses unaccounted survivors.
This branch is a work log: the result is not a complete nonexistence
proof, a Lean formalization, or a peer-reviewed publication.
