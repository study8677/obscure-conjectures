# Two more excluded packings in the order-325 36/37 row

Use the [exact spanning-tree projection and side-sector method](../2026-12-07-order-325-bipartite-sector-traces/PROOF.md)
and its [subsector extension](../2026-12-07-order-325-three-even-bipartite-sectors/PROOF.md).
We give fractional trace bounds for five ordinary bipartite sizes.

For all-even B3×11 with 22 edges, every leaf has degree two.
The eleven single omissions are allocated to the three hubs,
each requiring an odd omission count because its original
degree was eleven. Enumerate sorted triples, require a connected
base, and enforce minimum induced degree six on all high roots.
Only two count profiles survive. For all-even B4×11 of size32
or B4×12 of size30, each leaf has degree two or four. There
are six or nine degree-two leaves respectively. Record the
missing pair of hubs for each degree-two leaf; six pair counts
encode the pattern up to leaf permutation. Their sums at each
hub must have the appropriate parity (odd for side-size 11,
even for 12). Quotient the hub permutations and filter minimum
high degree six. Seven and eight profiles, respectively, survive.
For the odd B7×9 base of size59, four edges are missing and
the complement degrees are even. These edges form a single C4.

For a projected low let w be its hub coordinate sum, v its
whole leaf zero-sum squared norm, and u_X and v_X its sum
and zero-sum squared norm on the leaves of degree two.
For each profile the exact script bounds q below by
αw+βv+γu_X+δv_X minus the positive deficits. The parameters
(α,β,γ,δ) are (13/11,71/98,0,0), (802/625,209/375,−12/625,72/625),
(143/112,15/28,−1/28,9/56), and (5/3,3/16,0,0) in the above
order. All norms come from the retained spanning-tree bit
patterns, using the usual outside-charge and short-residual
filters. Multiplicity bounds for any positive deficits use the
residual sum and common-neighbor cutoff. Summing, use the
graph-vector identity for w,u_X (which are exact even when γ
is negative), and minimum-nine sector lower bounds for v,v_X.
The checker calculates the exact weakest bounds over the
profiles, and the Lean file checks the output arithmetic.

For the ordinary star with eleven highs, a projection marks
k leaves, with norm squared q=k−k²/12, hub coordinate w=k/12
and zero-sum leaf squared norm v=k−k²/11. The identity
q=w+(11/12)v holds term by term. The graph-vector sum and
leaf sector yield the indicated lower trace without deficits.

| Ordinary profile | 32/33 | 36/37 |
|---|---:|---:|
| even B3×11, 22 edges | 2893/1470 | 3541/1750 |
| even B4×11, 32 edges | 272/105 | 5024/1875 |
| even B4×12, 30 edges | 2543/980 | 9393/3500 |
| odd B7×9, 59 edges | 24719/5040 | 29963/6000 |
| ordinary star, 11 edges | 99/140 | 1067/1500 |

In 36/37 the first three cannot coexist: their traces add to
at least 387797/52500>6. The last two cannot coexist with a
14-high cocktail-party component either. The latter's bound is
[97/125](../2026-12-07-order-325-petal-singleton-base-only/PROOF.md);
including it makes the total at least 38887/6000>6.
The spans are orthogonal, so the trace sums apply.
Neither result excludes the complete candidate spectrum.
