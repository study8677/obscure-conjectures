# Trace bounds for twelve-high minimum-cost E7 sections

Use the [minimum E7 cap of twelve](../2026-12-07-order-325-minimum-e7-cap12/PROOF.md)
and the 27-root unit-dot Gram fixture, at common projection
squared norm 3/2. This checkpoint considers the maximum remaining
size, twelve highs, in the two order-325 spectral rows.

The exact checker selects all twelve-root sets with even induced
degree and minimum induced degree six. It quotients them under
36 section symmetries. If two roots r_i,r_j have inner product
one, their difference is a norm-two root perpendicular to the
common projection; reflection in the difference acts on the
root section by the formula recorded and checked on Gram rows
in the script. Direct orbit traversal shows 107,388 selections
in 16 orbits, of which three are rank deficient. For one of the
thirteen rank-seven orbits, the twelve roots have the Gram
graph of the line graph of K2,6: they split into two cliques of
six with precisely a perfect matching across. The checker verifies
this recognition, so this orbit does not give a genuinely
nonordinary component.

For every orbit of full rank, choose seven retained independent
roots and solve every basis-bit assignment. Retain squared norm
q≤3 and bit evaluations on the entire retained section. Write
z_j for the projection's evaluation against the j-th root in the
full 27-root section and s=Σ_j z_j/18. Reject patterns incompatible
with the outside common charge or the short-residual parity rule
as in the [previous E7 calculation](../2026-12-07-order-325-minimum-e7-cap13/PROOF.md)
and the [bipartite deficit checker](../2026-12-07-order-325-dense-three-hub-traces/PROOF.md).
For each allowed pattern use the residual-sum multiplicity bound:
N lifts have common residual charge 1−s and residual squared
norm sum bound N(3−q)+N(N−1)(1−q). Use also the common-high-neighbor
cutoff for the row when applicable.

The [witness file](certificate.json) gives one rational coefficient
vector d for each full-rank orbit. No optimization solver is
needed to verify a witness. For each low projection with coefficient
dot d·z above its q, subtract the positive deficit times the
multiplicity bound. The low vector sum pairs with root j to
M−Σ_{i retained}G_ij, where G is the fixed Gram fixture, so the
sum of d·z is computed exactly. The resulting certified low
trace is at least 165/2 or 201/2, respectively, in every
nonordinary orbit; the K2,6 orbit has a separate weaker bound.
Add the high trace 24. The compressed trace is
63+(M−14)t+(M−9)(3/2)M/325. Thus genuinely nonordinary
twelve-high minimum E7 sections have t≥131/70 and 561/250
in the two rows. The entire spectral rows remain open.
