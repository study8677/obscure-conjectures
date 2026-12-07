# Two-sided common-direction moments remove nineteen more mixed profiles

This is an exclusion within the star/cocktail-party batch of the
order-325 degree-36/37 row. Use the
[original finite type method](../2026-12-07-order-325-star-cocktail-farkas-certificates/PROOF.md),
[absence of C7](../2026-12-07-order-325-no-c7-in-mixed-batch/PROOF.md),
[no C4+C6 half pair](../2026-12-07-order-325-no-c4-c6-paired-halves/PROOF.md)
and [C6 paired count cap](../2026-12-07-order-325-c6-owner-pair-cap/PROOF.md).
These checkpoints leave 27 mixed multisets.

## Frame constraints on the low types

Let F be the full frame operator, P the vector of unit pairing
with every graph vertex in the model, and C=||P||²=25/3.
The [established spectral frame form](../2026-12-07-order-325-balanced-trace-budget/PROOF.md)
is F=9I+25Π+30Π_P, with Π an orthogonal projection perpendicular
to P. For any vector v, put N=||v||² and D=P·v. Then

    9N+30 D²/C ≤ v·Fv ≤ 34N+5 D²/C.

Indeed 0≤||Πv||²≤N−D²/C. Both directions matter: this tests
not only the minimal trace but also which correlations are
too large to lie in the permitted eigenspaces.

For a particular packing, group its high components by
type. Write P_j for the sum of the projections of P onto
the components in group j; Q is the component of P off
all high spans. These directions are orthogonal. Their
squared norms W_j are the sums of the component common
costs, and W_Q is the unused budget. For a test vector
v=Σ_j a_j P_j+a_Q Q we have N=Σ a_j² W_j, D=Σ a_j W_j,
including the index Q. Its squared evaluations on the highs
sum to H=Σ_j a_j² h_j, where h_j is the number of highs
in the group. A low's pairing with P_j is its type charge
s_j; its pairing with Q is exactly 1−Σ_j s_j. Thus the
sum over all lows of the squared test evaluation obeys

    9N+30 D²/C−H ≤ Σ_lows (Σ_j a_j s_j+a_Q(1−Σ_j s_j))²
                 ≤ 34N+5 D²/C−H.

For fixed test coefficients the squared expression is a
known rational number per type, so the two inequalities
are linear bounds on their aggregate counts. They require
no assumption that the low's residual is one-dimensional.

## Exact witnesses

Use the coordinate directions in the group-plus-Q space
and all sums and differences of two distinct coordinates.
These directions suffice for eighteen exclusions. One
further profile uses additional integer-valued directions
recorded in the certificate. Every direction, including
an added one, is valid by the same frame inequality.

Append each squared moment and its negative to the vector
of type features with the corresponding lower bounds.
The prior charge equalities, sector bounds, projected
trace cap and paired count cap stay in place. A certificate
assigns an integer weight to each feature; unrestricted
signs are permitted for equalities, and all weights on
lower-bound features are nonnegative. The replay verifies
that the weighted combination is at most zero on every
allowed type, yet its weighted lower bound over the
actual lows is strictly positive. This is a contradiction
using exact rational arithmetic, independent of any solver
used to find the witness.

The nineteen checked witnesses eliminate nineteen of the
preceding 27 mixed profiles. Eight remain in this particular
batch. No claim about other component families, realization
of these eight, or the full degree-36/37 row is made here.
