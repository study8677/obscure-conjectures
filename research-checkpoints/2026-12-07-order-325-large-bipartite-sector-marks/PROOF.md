# A sparse-mark sector bound for large ordinary bipartite components

This is a uniform component restriction for the two order-325 rows.
Use the [compressed frame and sparse integer gauge](../2026-12-07-order-325-balanced-trace-budget/PROOF.md).
Write a,b for the side sizes of an ordinary connected bipartite base
with v=a+b≥17 sites and m edges. Let M be 35 or 39, H be the number
of high vertices (154 or 84, respectively), and L=325−H be the number
of lows. The cited gauge lemma gives an integer representative z of
each low projection with at most k signed unit marks, where k=3 in
general, or k=2 when the connected base has all degrees odd.
Projection removes the signed side-indicator direction; its
squared norm is at least (1−k/v) times its number of marks.

## Two simultaneous side resources

From the low-neighbor counts of the highs, there are integers D₁,D₂
with D₁+D₂=M such that the aggregate signed mark sum at site i is
D₁−dᵢ or D₂−dᵢ according to its side. This follows because on an edge
ij the two sums add to M−dᵢ−dⱼ, and the base is connected.
Thus the signed sums on the two sides are s₁=aD₁−m and s₂=bD₂−m.

For a side W of n sites let c_W(w) denote the signed sum of its
marks in one low w, and Q_W the total unsigned count on that side
among all lows. The low's squared projection onto the zero-sum
sector of W is its unsigned mark count there minus c_W(w)²/n:
removing the gauge direction has no effect on this sector, and
the marks are 0, +1 or −1. The sector has dimension n−1 and
the frame has minimum eigenvalue nine there. The m high vectors
of the component contribute m(1−1/n) and the other highs zero.
So over the lows this sector contributes at least (9−m/n)(n−1).

Since c_W is integer, c_W(w)²≥|c_W(w)|. Summing gives a lower
bound |s_W| on Σ c_W², while Cauchy–Schwarz across the L lows
independently gives s_W²/L. Also Q_W≥|s_W|. Taking a ceiling,
any side must therefore use at least

    R(n,s) = max(|s|, ceil((9−m/n)(n−1) + max(|s|,s²/L)/n))

marks. Both sides must satisfy the bound for the same integer D₂.
Since |bD₂−m|≤kL, it suffices to check D₂ between
ceil((m−kL)/b) and floor((m+kL)/b), inclusive. Let Q be the
minimum of R(a,a(M−D₂)−m)+R(b,bD₂−m) over this interval.
If the interval is empty or Q>kL, the component is impossible.
Otherwise its compressed trace is at least 2m+(1−k/v)Q.
Use the compressed-trace identity to get

    t ≥ [2m + (1−k/v)Q − 9(v−1) − (M−9)abM/(325v)] / (M−14).

If this exceeds seven (32/33) or six (36/37) the component is
impossible. In all other cases it remains a necessary bound
that may be added across orthogonal high components.

## Illustrative exact applications

All of these profiles use k=2. In 36/37, the 5-by-53 base with
63 edges and the 6-by-52 base with 84 edges would require 507
and 485 marks, above the shared 482 budget. The 10-by-14 base
with 82 edges and the 9-by-15 base with 84 would require trace
1057/150 or 158/25, above six. The 8-by-42 base with 84 edges
requires at least 17091/3125 and is not excluded by this result.
In 32/33, the 7-by-45 profile with 77 edges would need 440
marks, above 342. Whole spectral rows remain open.
