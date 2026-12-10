# Fourth diagonal: geometric limit for every k ≥ 3

For n=k+4 and M=n+k, the infimum of the ordered tangent energy
of M unit vectors in Rⁿ tends to 4k(k−1) as its real scale goes to
positive infinity. This is the geometric part of the fourth diagonal,
not a resolution for all n and k. The Lean statement is
`AwgnCompletion.fourth_diagonal_variational_squeeze`.

The two smaller limiting rank branches use the existing block projection
lower bounds. In the saturated branch all blocks are antipodal pairs.
Rotate their limiting axes to the coordinate axes and extract a subsequence
of square-root-scaled pair centers normalized by a compact weight. Limits
with vanishing weight define nonzero directions in the remaining plane.
They are pairwise nonacute, so at most four exist. The zero-direction case
uses the planar selector of PLANAR_SELECTOR_GENERAL.md; one direction
uses its closed half-plane selector; two directions use the acute polar
or the opposite-ray scalar transfer; three use the positive-span or
degenerate clipped-weight transfer; four form two opposite orthogonal
pairs and use the two simultaneous receiver transfers. In the last cases,
convex group combinations are converted to distinct true code-block
pairs by choosing one representative at a time and retaining their
distinct macro labels. Each chosen block pair contributes eight ordered
site terms. The root theorem is uniform over code sequences, and the
square-root bridge covers arbitrary positive real scale. The general
upper construction supplies the matching bound.

The finite exact script `scripts/verify_general_three_four_rays.py`
tests 144 rational unit-code fixtures in each of the three-heavy
spanning, three-heavy degenerate, and four-heavy cases. It checks
chosen representatives, distinctness, count and clipped-linear energy
in those fixtures, not the full continuous multiscale transfer.
Other replays and their scope are in PLANAR_SELECTOR_GENERAL.md.
The geometric proof needs no receiver premise. The separate wrapper in
PROOF_FOURTH_DIAGONAL_PAPER_INTERFACE.md invokes the paper’s published
receiver bound. Independent Codex review and public repository submission
are not complete.
