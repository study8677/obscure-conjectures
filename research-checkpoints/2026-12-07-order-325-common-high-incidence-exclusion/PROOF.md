# Excluding five mixed profiles by common-high incidence

The five profiles, listed in the [manifest](manifest.json), are in the
degree-36/37 row at order 325. They include `4,18,19,20,23,23`,
corresponding to K₃,₉ / S₉ / S₁₁ / S₁₃ / 2 C₆. We keep the [preceding low-type constraints and branch rules](../2026-12-07-order-325-weighted-triangle-exclusion/PROOF.md).
Two additional necessary tests suffice to exclude all five profiles.
No special restriction on paired C₆ marks is used.

## All-low common-high incidence bound

Fix one low vertex v of a present type i. Write N_H(v) for its high
neighbors and k_i for their number. For each high h in N_H(v), its
total degree is 37. If its degree within the high graph is d_H(h),
then exactly 37−d_H(h) lows are adjacent to h, including v. Counting
the same incidences by low vertex gives

    sum over low w != v of |N_H(v) intersection N_H(w)|
      = sum over h in N_H(v) of (37 - d_H(h)) - k_i.

In a complete bipartite line-graph component of base size a+b,
d_H(h)=a+b−2. A star is included with a=1. In a cocktail component C_k,
d_H(h)=2k−2. The checker computes the minimum and maximum of the right
side over the possible component layouts of i.

For a pair of types i,j, compute overlap bounds L_ij,U_ij over all
component layouts and overlap cardinalities realizing either low
Gram bit, by the
[residual Cauchy test](../2026-12-07-order-325-mixed-pair-degree-triangle-exclusions/PROOF.md).
For each projected dot in a slot group one need keep only the smallest
and largest total overlap at that dot: matching subsequent slot groups
adds overlaps and dots independently. For a pair with neither bit,
there is no actual pair; take zero bounds in the row and keep the
existing conflict rule. In particular a self-incompatible type can
have at most one member. Put D_min,D_max for the left incidence
total's necessary interval after removing v. Every count vector
with n_i>0 now satisfies

    sum_j U_ij n_j >= D_min + U_ii
    sum_j L_ij n_j <= D_max + L_ii.

The added terms remove the v counted in its own type. For propagation,
the upper bound on a lower-bound row is computed using upper frequency
bounds on its nonnegative coefficients and lower frequency bounds on
its negative coefficients. This also handles the second incidence
inequality when written with negative coefficients.

## Integer row tightening and replay

Multiply each base row by the positive least common multiple of the
denominators of its coefficients. Do not round the right side at this
step. At a branch let l_i and u_i be the surviving integer bounds.
Writing n_i=l_i+y_i, a row with scaled integer coefficients a_i
has left side s+g z for an integer z, with
s=sum_i a_i l_i and g the gcd of the coefficients of the varying
columns (u_i>l_i). If g>0 a required equality must have right side
congruent to s modulo g. A required lower bound b is equivalent to
the stronger real relaxation bound s+g ceil((b−s)/g), for these
integer counts. If g=0 the left side is fixed at s, so check that
fixed value directly. This argument does not require any unattested
lattice saturation.

The five serialized trees contain 95 covering splits, 85 exact rational
dual leaves, and 15 exact residue leaves. The independent checker
reconstructs all rows and validates every branch and leaf. A separate
script also replays 6,243 type pairs without min/max overlap pruning.
This excludes five of 34 profiles in the single-nonstar-complete-base /
cocktail family, leaving 29 in that family only. The whole degree
row and the overall conjecture remain open.
