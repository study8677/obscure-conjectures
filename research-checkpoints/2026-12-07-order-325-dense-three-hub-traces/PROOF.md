# Fractional trace bounds for three small dense odd bipartite bases

Consider connected ordinary simple bipartite bases with three hub
sites, b leaf sites, h edges, and all site degrees odd. We treat
(b,h)=(9,23),(11,25),(13,27) in the two order-325 rows.
These are component bounds, not whole-row exclusions.

Every leaf has degree one or three, and thus loses either two
or zero edges from the complete base. Count the degree-one
leaves by the hub pair they omit, giving three counts. At each
hub the omitted degree is even (its actual degree and b are both
odd), so the three counts have equal parity. Their sum is
(3b−h)/2, here 2, 4, or 6, all even, so each count is even.
Up to a hub permutation, the possibilities are (2,0,0);
(4,0,0) or (2,2,0); and (6,0,0), (4,2,0) or (2,2,2).
Every possibility is checked. This also shows that the 25-edge
base with (a,b)=(3,9) is impossible: its count sum would be one,
forcing all three counts odd, with sum at least three.

## Exact bound

Use the [spanning-tree bit enumeration and side sector](../2026-12-07-order-325-bipartite-sector-traces/PROOF.md).
The script is standalone and enumerates all squared-norm-at-most-three
projections y by enumerating independent tree edge bits and checking
the rest. Let q=||y||² and s=p·y where p is the common projection.
It drops projections failing Cauchy–Schwarz for the residual charge
(1−s)²≤C(3−q), where C=325/M−3b/(3+b), or violating the
[short-residual condition](../2026-12-07-order-325-short-residual-and-rank9/PROOF.md)
(odd component high-neighbor count and q≥9/4).
Write w(y) for the sum of its three hub coordinates and v(y)
for the squared norm in the zero-sum leaf sector.

For each basis profile use q≥α w(y)+β v(y)−d_y, with d_y the
positive part of the deficit. The exact rational (α,β) values are
(11/9,13/20), (13/11,71/98) and (15/13,137/176) for b=9,11,13.
The Python checker computes each d_y rather than assuming a
profile formula. Any positive deficit has bounded multiplicity:
if N low vectors have projection y, their residual sum has
squared norm at most N(3−q)+N(N−1)(1−q). By its common charge it
has squared norm at least N²(1−s)²/C. Thus, for x=q−1+(1−s)²/C>0,
N≤floor(2/x); the checker verifies x>0 on every positive deficit.
Also N≤1 if its number of component high neighbors exceeds
17 or 21 in the respective rows, by the
[low common-neighbor bound](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md).

The certificate calculates the aggregate loss D by summing
d_y times these multiplicity bounds. The coordinate sum gives
Σw=3bM/(3+b)−h, and the leaf sector gives Σv≥(9−h/b)(b−1).
Use these to lower bound the low trace by
α(3bM/(3+b)−h)+β(9−h/b)(b−1)−D. Adding high trace 2h
and using the compressed-frame trace identity yields the table.
Take the weakest bound over a size's possible omitted-pair counts.

| (b,h) | 32/33 | 36/37 |
|---|---:|---:|
| (9,23) | 109/60 | 947/500 |
| (11,25) | 228421/113190 | 277547/134750 |
| (13,27) | 499087/240240 | 602619/286000 |
