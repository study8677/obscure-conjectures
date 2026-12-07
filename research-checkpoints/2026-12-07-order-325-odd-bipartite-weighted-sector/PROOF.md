# A weighted sector bound for odd ordinary bipartite components

Let the base of a connected ordinary high component have odd
site degrees, sides a<b and v=a+b≥18, and m edges. We work in
the same two order-325 rows (M=35 or 39). Use the
[sparse integer gauge](../2026-12-07-order-325-balanced-trace-budget/PROOF.md):
a low has at most two signed unit marks in a representative z,
and its projection y is obtained by removing the signed-side
indicator component. Its low-to-high edge sums must be bits.

Let q be the squared norm of y, w the sum of y on the smaller
side, and e its squared norm projected to the zero-sum sector
of the larger side. Set α=(v−1)/b and
β=[b(b−2)−a(a−1)]/[v(b−2)]≥0. The two marks, if present,
are either both positive or are a negative mark and a positive
mark at a neighbor on the opposite side: any negative mark
needs a neighboring positive mark, otherwise a high bit is −1.
For counts q_A,q_B and signed mark sums s_A,s_B, put T=s_A−s_B.
Then q=q_A+q_B−T²/v, w=s_A−aT/v, and e=q_B−s_B²/b.

By substitution, q−αw−βe has the following values, with
D=b v(b−2)>0. Both coefficients are rational.

| Mark type | Difference |
|---|---:|
| none, or one positive on the smaller side | 0 |
| one positive on the larger side | a(a−1)/D |
| two positive on the smaller side | −2/v |
| two positive on the larger side | 0 |
| positive on each side | [a(a−1)+2b(b−2)]/D |
| smaller positive, larger negative | (a−1)[2a(b−2)+a+2b(b−2)]/D |
| smaller negative, larger positive | [a(a−1)+2ab(b−2)+2b(b−2)²]/D |

Only two positive marks on the smaller side reduce the comparison.
For each unordered support that projection has q=2−4/v≥16/9.
Three lifts would have residual squared norms 3−q and pair dots
at most 1−q, so their residual sum would have squared norm at
most 15−9q<0. Thus each support occurs at most twice and the
total deficit is at most 2a(a−1)/v.

The graph vector sum gives Σ_lows w=abM/v−m. As in the
[side-sector proof](../2026-12-07-order-325-bipartite-sector-traces/PROOF.md),
the zero-sum larger side has trace at least 9(b−1); the highs
contribute m(1−1/b), so Σ_lows e≥(9−m/b)(b−1). Consequently
the low trace is at least

    α(abM/v−m) + β(9−m/b)(b−1) − 2a(a−1)/v.

Add high trace 2m and subtract 9(v−1)+(M−9)abM/(325v)
before dividing by M−14 for the fractional middle-trace bound.
For example in 36/37 the 3-by-37 base with 39 edges has
t≥392577/185000, and the 8-by-42 one with 84 edges has
t≥35343/6250. This bound does not exclude an entire row.
