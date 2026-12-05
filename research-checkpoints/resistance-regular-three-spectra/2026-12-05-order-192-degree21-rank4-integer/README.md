# Degree 21/22, multiplicity four: seven retained bases remain

This exact partial checkpoint addresses degrees 21 and 22 (144 and
48 vertices), with positive Laplacian roots 4, 16 and 24 and multiplicity
four at 4. From 7,121 generated basis candidates the directional-cap
checker retains 6,884. The initial rational certificate pass leaves
69; the exact compatibility trees close 53 of those, and integer
branches close nine more. The seven remaining retained basis indices
are printed by the replay. This does not exclude the spectrum.

Run `bash replay.sh` in the complete repository checkout. It verifies
archive digests and regenerates the basis ledger and cap decisions.
It then verifies the initial rational certificates, each closed leaf
in the compatibility trees, and all branches of nine supplemental
integer proofs. The replay requires Python 3, a C++17 compiler, zstd,
tar and sha256sum, not an LP or MILP solver.

## Basis, compatibility and integer splits

The Gram frame has scale S=240 and the total squared norm of the
low rows is 576. They span dimension at least three, since a
two-dimensional subframe could have trace at most 2S=480.
Choose a maximum-volume basis of four rows with at least three low
rows. For completeness of the determinant cutoff, Cauchy–Binet
gives the total squared volume S⁴. The same sum weighted by the
number k of low rows in the basis is 576 S³ (the volume-weighted
inclusion formula follows by fixing the selected row and applying
Cauchy–Binet in its perpendicular space). Subtracting two times
the unweighted sum gives 96S³. Ineligible terms have k−2≤0, and
eligible terms have k−2≤2, yielding the bound in the generator.

As in the [original exact Gram method](../2026-12-05-order-192-first),
the code pool respects the norm, pairings and maximum-volume
conditions. Pairwise tests also check the determinant minors of
two-column replacements when the replacement is an eligible
basis. Every real basis row is mandatory. A profile of squared
norm q has an exact count cap from its directional second moment,
after subtracting the mandatory rows. For incompatible profiles
with caps c_i and c_j, at most one population is positive, so
c_j x_i+c_i x_j≤c_i c_j. A compatibility branch excludes one or
the other of two incompatible profiles, and necessarily covers
every possible graph support.

For a supplemental branch we also use integrality: populations,
neighbor counts, and the auxiliary halves of parity differences
are integers for any graph. For any such variable u and integer b,
u≤b or u≥b+1 covers all possibilities. The verifier checks both
branches. It verifies each terminal contradiction by integer
multipliers to the linear system, with nonnegative multipliers
on inequalities. The numerical LP solver was used for discovery,
not for any verification.
