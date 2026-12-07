# Fractional middle-trace bounds from bipartite coordinate sectors

Use the [compressed-frame trace](../2026-12-07-order-325-balanced-trace-budget/PROOF.md)
and [short residual condition](../2026-12-07-order-325-short-residual-and-rank9/PROOF.md).
We treat the ordinary base K2,8 and the ordinary odd-degree base with
parts 3 and 11 and 27 edges. In the latter case the complement within
K3,11 has six edges and all degrees even. Any such nonempty bipartite
simple graph decomposes into even cycles of length at least four
(follow edges until a cycle repeats a vertex and remove the cycle).
Six edges therefore give a single C6. All such omissions are isomorphic.

## Sector constraints and exact projection replay

In a connected simple bipartite base of parts a,b with h edges,
the high-component space is perpendicular to the signed side
indicator. A high root is eᵢ+eⱼ, and its common projection p
has coordinate b/(a+b) or a/(a+b) by side. All low pairings with
the high roots are bits. Choose an oriented spanning tree starting
at a root site with integer potential zero. Given the bits on
the tree, the child potential is its edge bit minus its parent
potential. Any other potential with the same tree edge sums
differs by a multiple of the signed indicator (propagate this
difference down the tree). Projection perpendicular to that
indicator then gives the unique ordinary projection y. Checking
the remaining edge bits and q=||y||²≤3 exhausts all possible
projections. The exact independent Python checker implements this
calculation for the two bases.

For a side W of size n, write v_W(y)=Σ_{i in W}yᵢ²−(Σ_{i in W}yᵢ)²/n.
This is squared length in the zero-sum sector of that side. The sector
is in the ordinary component span and perpendicular to p. Its
dimension is n−1, so its total trace is at least 9(n−1) from the
frame spectral minimum. Each of the h high roots contributes
1−1/n to the sector trace, and highs outside the component contribute
zero. Therefore the lows obey Σv_W(y)≥(9−h/n)(n−1).
Also the sum of the low projections is M p minus the vector of
base degrees, by the whole-graph vector sum. In particular on the
hub side A one has Σ_lows Σ_{i in A} yᵢ = abM/(a+b)−h.

## Complete K2,8

On all 258 projected patterns Python certifies
q≥Σ_{i in A}yᵢ+v_A(y)/5+4v_B(y)/5.
The side sector bounds are one and 49, so the low trace is at least
8M/5−16+1/5+4·49/5. This is 397/5 or 429/5 in the two rows.
Add high trace 32 and use the common projection squared norm 8/5
and rank nine in the trace identity. The fractional middle trace
is at least 216/175 or 776/625, respectively.

## K3,11 with six-cycle omitted

There are 610 projected patterns before checking the outside common
charge and parity. We drop a pattern when (1−s)²>(325/M−33/14)(3−q),
where s=p·y; this follows by Cauchy–Schwarz outside the component.
We also drop a pattern with an odd high-neighbor count inside the
component and q≥9/4: by the short residual lemma the low cannot
meet an exterior high, contrary to even total high-neighbor parity.

For each remaining pattern Python checks
q≥(13/11)Σ_{i in A}yᵢ+(71/98)v_B(y),
except exactly three patterns of deficit 1/7, all with q=12/7
and 18 component high neighbors. In 32/33 each such pattern can
occur at most once, since two copies would share 18 high neighbors
but the [low common-neighbor upper bound](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md)
is at most 17. In either row it can occur at most twice:
three identical projections would have residual squared norms 9/7
and mutual residual dots at most 1−12/7=−5/7, giving a sum with
squared norm at most 27/7−30/7<0.

The sector bound on the eleven-leaf side is 720/11. The low trace
is thus at least (13/11)(33M/14−27)+(71/98)(720/11)−D/7, where
D=3 or 6 in the two rows. These are 121365/1078 or 132915/1078.
Add high trace 54 and use common projection squared norm 33/14
and rank thirteen. The fractional middle trace is at least
77227/37730 or 279267/134750, respectively. These bounds do not
exclude either complete spectral row.
