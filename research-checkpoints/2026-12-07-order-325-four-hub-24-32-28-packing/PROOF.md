# Excluding the 24＋32＋28 four-hub packing in degree 36/37

Use the [bipartite coordinate-sector method](../2026-12-07-order-325-bipartite-sector-traces/PROOF.md)
with its [two-sector extension](../2026-12-07-order-325-three-even-bipartite-sectors/PROOF.md).
We compute lower bounds for three ordinary bipartite component
profiles in the order-325 rows.

For the even 4-by-8 base of 24 edges, four leaves have degree
two and four degree four; for even 4-by-9 with 32 edges, two
have degree two and seven degree four. The omitted hub-pair
multiplicities at the degree-two leaves determine the base up
to leaf permutations. At each hub the sum of its omissions is
even or odd according as the opposite side has size eight or
nine. Enumerate these pair counts modulo hub permutations
and keep minimum high degree six. In 4-by-8 four profiles
survive; in 4-by-9 each hub misses one edge, so the one profile
is two disjoint omitted pairs. For odd 4-by-10 with 28 edges,
nine leaves are degree three and one degree one. Record
singleton and triple omissions as before and require odd omitted degrees at the hubs, since their actual
degrees are odd and the complete base gave them degree ten. Four profiles survive the
minimum high-degree filter.

Write w for the hub coordinate sum of a low projection,
e_B for its whole leaf zero-sum squared projection, and
u_X,e_X for the coordinate sum and zero-sum squared projection
on a specified leaf subset X. The exact checker uses comparison
q≥αw+βe_B+γu_X+δe_X minus the individually computed deficits.

| Base | X | α | β | γ | δ |
|---|---|---:|---:|---:|---:|
| even 4-by-8, 24 | degree-two leaves | 149/112 | 1/6 | 5/56 | 5/14 |
| even 4-by-9, 32 | degree-two leaves | 13/10 | 23/50 | 1/100 | 1/25 |
| odd 4-by-10, 28 | degree-three leaves | 46/35 | 32/63 | −1/63 | 1/14 |

The consistent spanning-tree bit projections give the complete
necessary finite list. Apply outside common charge and
short-residual parity, then the residual multiplicity and
common-neighbor cap for every positive-deficit projection.
The coordinate sum terms are exact by the full vector sum,
and the sector terms use minimum eigenvalue nine less the
explicit high traces. The resulting weakest necessary
fractional middle-trace bounds over profiles are:

| Base | 32/33 | 36/37 |
|---|---:|---:|
| 4-by-8, 24 | 5011/2205 | 2109/875 |
| 4-by-9, 32 | 146894/61425 | 182606/73125 |
| 4-by-10, 28 | 1889/735 | 2329/875 |

Their sum in the 36/37 row is 553496/73125>6. Orthogonal
component spans share the total six-dimensional middle-space
trace budget, so these three components cannot coexist.
This is not an exclusion of the complete row.
