# Compressed frame trace versus integer gauge marks

Use the [connected ordinary base and sparse-gauge setup](../2026-12-07-order-325-small-bases-and-gauges/PROOF.md), [325 degree/parity identities](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md), and the [common vector and frame setup](../2026-12-07-order-325-rank11-common-axis/PROOF.md). In order 325 the two rows have \((M,S,g)=(35,30,7)\) and \((39,34,6)\), where \(9,S,M\) are the frame eigenvalues, \(g\) is the multiplicity of \(S\), and the \(M\)-eigenspace is spanned by \(P\) with squared norm \(325/M\). The high full degree is \(M-2\). The positive Laplacian multiplicities at roots \((5,26,35)\) are \((7,64,253)\), and those at roots \((5,30,39)\) are \((6,72,246)\), obtained from the count 324, the degree sum, and the sum of \(d^2+d\). These identities are also replayed below.

Let \(U\) be the span of an ordinary bipartite high component with site sides of size \(a,b\), \(v=a+b\ge17\), \(m\) base edges, and rank \(v-1\). The component contribution to the squared projection of \(P\) is \(ab/v\). Every low projection has an integer gauge representative \(z\) with \(T=z\cdot s\) and \(|T|\le v/2\), where \(s\) is the alternating sign vector. Put \(q=\sum_i z_i^2\). The projected norm squared is \(q-T^2/v\le3\). Each projected coordinate has absolute value at least \(|T|/v\), so \(q\le6\). Since \(|T|\le q\), for \(v\ge17\) the same inequality successively gives \(q\le5\), \(q\le4\), and \(q\le3\). Thus \(z\) consists of signed unit marks. Write \(k=3\) for the general bound. If the base is all odd, its total number of sites is even by degree parity, hence \(v\ge18\); three signed marks would give an odd internal high-neighbor count. The low residual then has squared norm at most \(9/v\le1/2\) and cannot meet an outside high: in the equality case it would have to equal half that high, and a high neighbor in the same outside component gives a forbidden half bit. Thus for an odd base we can use \(k=2\). For either choice \(q\le k\) and
\[
\|\operatorname{proj}_U w\|^2=q-T^2/v\ge (1-k/v)q.
\]

## Mark sum determined by the base

For a site \(i\), sum the signed ordinary marks of the integer representatives of all lows and call the result \(A_i\). The sum \(A_i+A_j\) on every base edge \(ij\) is exactly the number of low neighbors of the associated high, since the integer gauge is invisible to edge bits. That high's induced high degree is \(d_i+d_j-2\), so \(A_i+d_i+A_j+d_j=M\). Connectedness gives constants \(D_1,D_2\) for \(A_i+d_i\) on the two sides with \(D_1+D_2=M\). The total signed mark count is \(aD_1+bD_2-2m\). Because the total unsigned count dominates this, the lower bound on the compressed trace is
\[
\operatorname{tr}(\Pi_U F)\ge 2m+(1-k/v)(aD_1+bD_2-2m).
\]
The term \(2m\) is from the component highs, while other high components are orthogonal. If the larger side, say \(b\ge a\), has a site of degree at least three, it cannot have a negative mark in any low representative: that would require at least three positive neighbor marks as well. Hence \(D_2\) is at least the highest degree on that side and in particular at least \(\lceil m/b\rceil\). This gives an optional lower estimate for unbalanced sides.

## Spectral upper bound and balanced consequences

In the full vertex span, \(F=9I+(S-9)\Pi_S+(M-9)\Pi_P\), where \(\Pi_P\) is the orthogonal projection on the line of \(P\). Hence
\[
\operatorname{tr}(\Pi_U F)
=9(v-1)+(S-9)t_U+(M-9)\frac{abM}{325v},
\qquad t_U=\operatorname{tr}(\Pi_U\Pi_S).
\]
We have \(t_U\le g\). More generally the \(t_U\)'s over mutually orthogonal high components sum to at most \(g\), so a trace lower bound gives a fractional component resource that can be combined across components. Do not round it to an integer per component: \(t_U\) is a projection trace, not in general a dimension.

For \(a=b\) the signed count simplifies to \(aM-2m\). A necessary integer inequality, after clearing denominators, is
\[
325\bigl(2mk+(2a-k)aM\bigr)
\le 650a\bigl(9(2a-1)+(M-14)g\bigr)+(M-9)a^2M.
\]
We used \(S-9=M-14\) for these two rows. The replay intersects this inequality with \(m\ge2a-1\), \(m\le a^2\), the base parity \(m\equiv0\pmod2\) if all even and \(m\equiv a\pmod2\) if all odd, and the projection budget \(a/2\le325/M\). The table lists the largest rank-order allowance when informative; other local bounds still apply.

| Row | Side size | All-even upper | All-odd upper |
|---|---:|---:|---:|
| 32/33 | 10 | no new bound | 84 |
| 32/33 | 11 | 68 | impossible |
| 32/33 | at least 12 | impossible | impossible |
| 36/37 | 9 | no new bound | 31 |
| 36/37 | 10 | 24 | impossible |
| 36/37 | at least 11 | impossible | impossible |

In particular, this excludes the entire balanced \(18\times18\) type in 32/33 and the proposed one-component \(11\times11\), 84-edge profile in 36/37. The unbalanced bounds and fractional mode budget can be applied separately; no full spectrum is ruled out by this checkpoint.
