# Bit-conditioned common-high incidence

This is scoped to the 28 remaining component profiles in the
single-nonstar-complete-base/cocktail family of the order-325
degree-36/37 row. It builds on the
[common-high incidence checkpoint](../2026-12-07-order-325-common-high-incidence-exclusion/PROOF.md).

Fix a low vertex v of present type i. Put d=36−k_i for its degree within
the lows. Let W_0 and W_1 be its total common-high overlap with other
lows not adjacent and adjacent to it, respectively. Counting high
incidences gives D_min ≤ W_0+W_1 ≤ D_max. Triangles at v give W_1≥B_i,
where B_i=(684+k_i)/2−H_i−C(d,2) and H_i bounds its triangles involving
two highs. Both bounds are from the preceding checkpoints.

For each type j and each low Gram bit b, enumerate the minimum and
maximum common-high overlap simultaneously consistent with b and the
residual Cauchy inequality. Preserve both extrema per projected
dot when combining the component slots. An independent uncompressed
enumeration of the same local possibilities checks this pruning.

Let l be an integer and m a nonnegative integer. For each type j
take A_j as the upper bound on l times overlap for a nonedge, C_j
as the upper bound on (l+m) times overlap for an edge. A nonnegative
multiplier uses the upper overlap endpoint, a negative multiplier
uses the lower endpoint. If only one bit is possible, use the
available bound for both variables. If neither is possible, there
is no such pair, so set both bounds to zero and keep the pair conflict.

For every threshold t, a nonedge contribution is at most
A_j+max(0,C_j−A_j−t), and an edge contribution is at most the same
expression plus t. Denote the shared expression by z_j. Summing over
the other lows, precisely d edge contributions occur; the upper
bound is d t + sum_j z_j n_j − z_i. On the other hand, by the
established overlap and triangle bounds,

    l (W_0 + W_1) + m W_1 ≥ l D_* + m B_i,

where D_* is D_min when l is nonnegative and D_max otherwise. Hence
the necessary activated row

    sum_j z_j n_j ≥ l D_* + m B_i − d t + z_i.

These are valid with signed coefficients, and t is allowed to be
negative. The checker uses l∈{−1,1}, m∈{0,1,2}, and 0 and the
distinct values C_j−A_j as thresholds.

At each probe assume a type count is positive or zero. Replay
the exact rational dual, incompatible bound, or row-lattice
certificate for that assumption; then impose its opposite in
subsequent probes. A positive count imposes lower bound one, not
equality to one. A list of successful probes narrows its profile's
feasible low types. Unless the profile has a final contradiction
certificate, it is not excluded as a whole.

Exact replay proves 310 absences and 55 presences across the 28 profiles.
The 365 probe certificates consist of 257 rational dual certificates,
66 row-lattice obstructions, and 42 propagated contradictions. The
independent overlap checker agrees on 34,595 profile type pairs. No
profile is entirely excluded by this checkpoint, so the count stays
28. These are restrictions on hypothetical realizations, not actual
examples of graphs.
