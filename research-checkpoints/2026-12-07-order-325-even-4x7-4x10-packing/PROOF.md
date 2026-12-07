# Excluding a third type of 24+30+30 packing

In the order-325 degree 36/37 row consider an ordinary component
with an all-even 4-by-7 base of 24 edges and two ordinary
components with all-even 4-by-10 bases of 30 edges. As before,
the ordinary components are line graphs of connected simple
bipartite bases.

For the first base, leaves have degree two or four; there are
two degree-two leaves. The two omitted pairs hit each hub an
odd number of times, so the pairs form a partition of the
four hubs. This yields one isomorphism profile. For the second
base there are five degree-two leaves. Record the multiset of
five omitted pairs. Each hub must be omitted an even number of
times. Enumerate these multisets modulo hub permutations and
filter connectivity and minimum line-graph degree six. Two
profiles remain.

Apply the [exact sector computation](../2026-12-07-order-325-two-more-ordinary-packings/PROOF.md).
Let w and u_B be the coordinate sums on the hubs and leaves,
and u_X the sum on the degree-two leaves. Let v_B and v_X be
the squared zero-sum projections on the respective leaf sets.
The replay compares squared projected norm with rational
forms, charging all positive deficits by the multiplicity
caps, after filtering by parity and outside charge.

For 4-by-7 the form is (41/33)w+(5/33)u_X+
(7/33)v_B+(10/33)v_X. For 4-by-10 use the better bound from
the two forms
(63/50)w+(21/500)u_X+(47/91)v_B+(10/91)v_X
and (63/50)u_B+(7/125)u_X+(47/91)v_B+(10/91)v_X.
The second additional coefficient is the difference of the
coordinate weights for degree-two and degree-four leaves.
All weights here are on the actual projection, not the
scaled integer coordinates of the spanning-tree calculation.

The independently replayed low traces are at least 102 and
124 respectively. In the compressed-frame identity these
give fractional middle trace lower bounds 2796/1375 and
397/175. Distinct component spans are orthogonal; the sum
2796/1375+2·397/175=63242/9625>6 exceeds the available middle
trace and excludes the packing. The entire row remains open.
