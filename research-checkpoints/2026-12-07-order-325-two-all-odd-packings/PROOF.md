# Odd 17+26+41 and 19+26+39 packings in degree 36/37

We use [the earlier sector and multiplicity proof](../2026-12-07-order-325-two-more-ordinary-packings/PROOF.md)
for ordinary high components (line graphs of connected simple
bipartite bases). The smaller part is the hubs. The base
degrees are all odd. On every edge the two endpoint degrees
sum to at least eight.

## Base profiles

For 3-by-7 with 17 edges or 3-by-9 with 19 edges, exactly five
leaves have degree three. The other leaves have degree one
and are assigned to the three hubs in even counts, because
each hub already has odd degree five from the full leaves.
The possible sorted allocations are (0,0,2) for the first
base and (0,0,4), (0,2,2) for the second. Each hub meeting
a degree-one leaf has degree at least seven, as needed.

For 4-by-12 with 26 edges, seven degree-three leaves each omit
one hub, and five degree-one leaves each select one hub.
An allocation of t_i omissions and s_i selections at hub i
determines the base up to leaf permutations. We may sort the
four pairs (t_i,s_i). Then hub i has degree 7−t_i+s_i, odd
and at least seven if s_i>0, at least five otherwise. These
filters and connectivity leave exactly ten profiles.

For 5-by-9 with 41 edges, the four omitted edges form a
bipartite simple graph of even degrees, since the full base
has odd degrees on both sides. Such a nonempty graph contains
a cycle of length at least four. The omissions are therefore
a single four-cycle, giving one profile.

For 3-by-37 with 39 edges there is one degree-three leaf and
36 degree-one leaves. The [odd-site cap of thirteen](../2026-12-07-order-325-odd-hubs-cap13/PROOF.md)
forces all three hubs to have degree thirteen, so each has
twelve private leaves. For this large base the
[at-most-two signed unit mark gauge](../2026-12-07-order-325-balanced-trace-budget/PROOF.md)
exhausts the low projections. For the small bases the script
uses the spanning-tree bit method from two roots.

## Trace certificates

Use w for the sum of hub coordinates, v_B for the whole
leaf zero-sum squared norm and, when used, u_X and v_X for
the coordinate sum and zero-sum squared norm on the
degree-one leaves. The pointwise comparison is with the
specified linear combination minus the positive deficit.
The exact script applies the outside-charge and parity
filters and caps all deficit multiplicities as before.

| Base | Coefficients on (w, v_B, u_X, v_X) | Low trace bound | Fractional middle trace bound |
|---|---:|---:|---:|
| 3-by-7, 17 | (19/15, 7/15, 1/15, 2/15) | 2951/30 | 6571/3750 |
| 4-by-12, 26 | (5/4, 21/32, 0, 0) | 10341/64 | 21689/8000 |
| 5-by-9, 41 | (13/9, 5/14, 0, 0) | 5531/42 | 143/42 |
| 3-by-9, 19 | (11/9, 13/20, 0, 0) | 2313/20 | 931/500 |
| 3-by-37, 39 | (39/37, 1289/1400, 0, 0) | 2487813/7400 | 393687/185000 |

The bounds take the minimum among profiles for each base.
The sum of the first three middle traces is at least
2203083/280000>6. The second, fourth and fifth sum to at
least 9917721/1480000>6. Distinct components' spans are
orthogonal and the full budget is six. This excludes the
two stated packings only, not the row.
