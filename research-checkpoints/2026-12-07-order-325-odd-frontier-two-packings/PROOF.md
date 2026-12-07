# Two more impossible odd-bipartite-led packings in 36/37

Work in the two order-325 rows and use the [exact projection and
sector method](../2026-12-07-order-325-bipartite-sector-traces/PROOF.md).
The four component profiles are ordinary connected bases with all
site degrees odd. For (a,b,m)=(3,9,21) and (7,9,57), the six
missing edges from the complete bipartite base form an all-even
bipartite graph. They must form a single C6. The 5-by-7 base
with 35 edges is complete. In the 4-by-12 base with 28 edges,
each leaf omits either one or three hubs; exactly four leaves
have a triple omission. Use the omission counts and symmetry
as in the [dense 4-by-12 checker](../2026-12-07-order-325-dense-four-hub-traces/PROOF.md),
now with four triple omissions. Fifteen profiles pass the
minimum induced high-degree filter.

For the squared norm q of a projected low we use a comparison
αw+βe_B+δe_X, where w is its hub coordinate sum, e_B the
zero-sum coordinate norm squared on the entire leaf side,
and e_X the analogous sector on the three leaves of the
omitted C6 in the 3-by-9 case. No other case needs X. The
values of (α,β,δ) for the four listed profiles, in order,
are (11/9,5/8,1/12), (5/3,3/16,0), (11/7,1/36,0),
and (5/4,21/32,0).

The exact checker enumerates the complete set of spanning-tree
bit patterns, filters squared norm, outside charge and
short-residual parity, and subtracts the positive deficits
weighted by their multiplicity bounds. For each repeated
projection use the residual-sum squared-norm constraint and
the common-high-neighbor cutoff as in the linked method.
It uses the vector sum to compute total w, and minimum-nine
frame bounds for each horizontal zero-sum coordinate sector,
less the high projections into that sector. Hence the
weakest fractional trace bounds are:

| Base | 32/33 | 36/37 |
|---|---:|---:|
| (3,9,21) | 2267/1260 | 2819/1500 |
| (7,9,57) | 8173/1680 | 9961/2000 |
| (5,7,35) | 727/252 | 919/300 |
| (4,12,28) | 317/120 | 2723/1000 |

In 36/37 the 21-, 35- and 28-high profiles sum to at least
22997/3000 in fractional trace. They cannot coexist since the
budget is six. The 57-high profile also cannot coexist
with a 13-high ordinary star and a 14-high cocktail-party
component: their lower bounds are 1261/1750 for the star
(by the [star identity](../2026-12-07-order-325-ordinary-frontier-packings/PROOF.md)
with side size 13) and 97/125 for the
[cocktail-party component](../2026-12-07-order-325-petal-singleton-base-only/PROOF.md).
The summed bound is 90679/14000>6. These exclude two specific
packings, not the complete candidate spectrum.
