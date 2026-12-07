# Three odd bipartite component bounds

Use the [exact spanning-tree low projection replay](../2026-12-07-order-325-bipartite-sector-traces/PROOF.md)
and [sector deficit and multiplicity method](../2026-12-07-order-325-dense-three-hub-traces/PROOF.md).
Consider the ordinary connected components based on K3,7, K7,9,
or the odd 3-by-11 base with 23 edges. The two complete bases are
unique. In the last profile, each leaf has either zero or two
omitted hub edges. The five leaves with two omissions are grouped
by their missing hub pair. Each hub has even omitted degree,
so the three pair counts have equal parity. Their sum is five
and each is odd, so up to permuting hubs the counts are (3,1,1).

For the squared norm q of a projected low, compare against αw+βe
where w is its hub coordinate sum and e its squared projection
onto the zero-sum leaf sector. Use (α,β)=(9/7,1/2) for K3,7,
(5/3,3/16) for K7,9, and (13/11,71/98) for the 3-by-11 profile.
The Python checker constructs all bit projections using tree
bits and the actual base. It applies the outside-charge
Cauchy–Schwarz and short-residual parity filters, then sums
the positive deficits weighted by their multiplicity bounds.
These bounds use the squared norm of the residual sum for repeated
projections and the common-high-neighbor cutoff, as previously.
Subtract the full deficit allowance from the combination of the
hub coordinate and leaf sector constraints. Adding the high trace
and applying the compressed trace identity yields:

| Profile | 32/33 | 36/37 |
|---|---:|---:|
| K3,7 | 597/350 | 2247/1250 |
| K7,9 | 2801/560 | 10041/2000 |
| 3-by-11 with 23 edges | 225931/113190 | 275827/134750 |

In particular K3,7 and K7,9 cannot occur together in 36/37:
their fractional trace lower bounds sum to more than six and
the spans of the components are orthogonal. This only rules out
that combination, not the full row.
