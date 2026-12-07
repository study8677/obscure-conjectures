# Sector bounds in four ordinary bipartite families

Use the [exact spanning-tree projection and sector method](../2026-12-07-order-325-bipartite-sector-traces/PROOF.md)
and the [deficit-multiplicity calculation](../2026-12-07-order-325-dense-three-hub-traces/PROOF.md).
We treat connected ordinary bipartite bases in the two order-325
degree rows. All bounds apply to one high component, not to an
entire spectral row.

For the even 3-by-12 base with 24 edges every leaf has degree two.
Each therefore omits precisely one of the three hubs; the three
omission counts are even since each hub's degree is even. The
checker enumerates the sorted triples summing to twelve and
filters by the minimum induced high degree six. Also reject an
isolated hub, since the base is connected. Exactly three remain.

For the even 4-by-8 base with 28 edges, the complement within
K4,8 has four edges and all degrees even. Decomposing this simple
bipartite graph into cycles shows that it is a single C4.
Label its two leaf sites first. For the odd 4-by-12 base with 32
edges, leaf omissions have size one or three; there are precisely
two triple-omission leaves. Specify (tᵢ,sᵢ) at each hub as in the
[previous 4-by-12 checkpoint](../2026-12-07-order-325-dense-four-hub-traces/PROOF.md),
using T=2; sorted pairs with odd omitted degree parametrize all
profiles. Thirteen survive the minimum high-degree filter.
The fourth profile, the complete 5-by-9 base at 45 edges, is unique.

For every profile the Python checker enumerates the ordinary low
projections by their spanning tree bits, computes the permissible
outside charge and short-residual parity filters, and sums the
deficits with exact multiplicity bounds. For low projection y write
w for its hub sum and v_B for squared length in the zero-sum
leaf sector. The linear trace comparisons use α w+β v_B with
(α,β) as follows: (7/6,3/4) in 3-by-12; (113/84,2/7) in 4-by-8;
(5/4,21/32) in 4-by-12; and (13/9,5/14) in 5-by-9.
For 4-by-8 also add (5/42) times the coordinate sum and (5/21)
times the zero-sum squared length on the two omitted-cycle leaf
sites. Their low coordinate sum is (2/3)M−4, by the graph
vector sum; their one-dimensional sector has minimum frame
trace nine, with high contribution two, so its low trace
is at least seven. The hub sum and whole leaf zero-sum sector use
the corresponding bounds from the earlier checkpoint.

For each projected low, the positive part of the comparison
minus its squared norm is its deficit. The checker bounds the
number of lifts of each positive-deficit projection by the
residual-sum inequality and the common-neighbor cutoff, then
subtracts the sum of their individual deficit budgets. Adding
the high trace and applying the compressed trace identity gives
the weakest necessary trace for each size across its full list:

| (a,b,m) | 32/33 | 36/37 |
|---|---:|---:|
| (3,12,24) | 4183/2100 | 5111/2500 |
| (4,8,28) | 5081/2205 | 6397/2625 |
| (4,12,32) | 2997/1120 | 10987/4000 |
| (5,9,45) | 143/42 | 241/70 |
