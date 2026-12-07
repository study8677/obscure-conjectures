# The 12-high and 72-high even bipartite bases cannot coexist in 36/37

We consider complete K2,6 and the all-even 9-by-9 base with
72 edges in the order-325 spectral rows. The complete first
base is unique. In the second, the bipartite complement
within K9,9 has each site degree odd, so every site must
miss at least one edge. The nine omitted edges force every
site to miss exactly one; the base is K9,9 minus a perfect
matching.

Use the [exact spanning-tree projection enumeration and side
sectors](../2026-12-07-order-325-bipartite-sector-traces/PROOF.md)
and the [multiplicity deficit bounds](../2026-12-07-order-325-dense-three-hub-traces/PROOF.md).
For a projected low, write w for its hub-side coordinate
sum, e_A,e_B for its two zero-sum side sector squared norms,
and q for its squared norm. The trace comparisons have
form q≥αw+βe_A+γe_B minus the individually checked deficits.
For K2,6 use (α,β,γ)=(1,1/4,3/4) in 32/33 and
(7/6,0,5/8) in 36/37. For K9,9 minus a perfect matching
use (5/3,0,0) in both rows.

The exact checker constructs all projections pairing to bits
on the selected roots of each base, checks the outside charge
and short-residual parity conditions, and sums all positive
deficits weighted by their multiplicity bounds. The low
coordinate sum and frame minimum-nine side sectors then give
the following lower bounds on the compressed low contribution
and fractional middle trace:

| Profile | Low trace, 32/33 | Low trace, 36/37 | Middle trace, 32/33 | Middle trace, 36/37 |
|---|---:|---:|---:|---:|
| K2,6 | 135/2 | 593/8 | 81/70 | 1189/1000 |
| K9,9 minus matching | 285/2 | 345/2 | 403/70 | 1473/250 |

In 36/37, these two components would together require
fractional middle trace at least 7081/1000, more than the total
six. Their high-component spans are orthogonal, so the sum is
a necessary bound. This rules out their joint packing of the
84 high vertices, not the complete candidate spectrum.
