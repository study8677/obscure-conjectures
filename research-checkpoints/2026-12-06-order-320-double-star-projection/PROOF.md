# Projecting a marked low neighborhood onto both incident high stars

The four order-320 spectra have been reduced to attachment-free simple bipartite high line bases. We use the [37/38 mode analysis](../2026-12-06-order-320-37-38-a4-bipartite-modes/PROOF.md), [45/46 restrictions](../2026-12-06-order-320-45-46-a4-bipartite-mode-table/PROOF.md), [49/50 host bounds](../2026-12-06-order-320-two-a8-high-hosts/PROOF.md), and [least-root-four 57/58 mode analysis](../2026-12-06-order-320-57-58-a4-ordinary-only/PROOF.md) with its [large host bound](https://github.com/study8677/obscure-conjectures/commit/8e3b0bf29339b64abf418d3ac7456188d6055253). The checker tests broad supersets of the previous endpoint tables within the established host-size caps.

Consider a marked high edge whose base endpoint degrees are \(A,B\). Its two groups of high neighbors have sizes \(A-1\) and \(B-1\), and no cross edges because the underlying base is bipartite. Let \(k=c-A-B\) be the marked low population, and \(W\) the sum of the \(k\) low \(Q=cI-L\) vectors adjacent to the mark. The products of \(W\) with the marked high and the two high-neighbor sums are \(k,s_A,s_B\). Here \(s_A,s_B\) are nonnegative integers, and \(X=s_A+s_B\) is the total count of one-low triangles through the mark. The corresponding Gram is
\[
G=\begin{pmatrix}
2&A-1&B-1\\
A-1&A(A-1)&0\\
B-1&0&B(B-1)
\end{pmatrix},
\]
with an empty branch omitted. Indeed either branch separately has diagonal two and off-diagonal one; its products with the other branch vanish. Define \(L=s_A/A+s_B/B\) and \(R=1/A+1/B\). Schur elimination of the two branch terms gives the projected norm square of \(W\) in this three-vector span:
\[
q=\frac{s_A^2}{A(A-1)}+\frac{s_B^2}{B(B-1)}+\frac{(k-L)^2}{R},
\]
where terms for empty branches are zero.

The full frame center \(g\) pairs to one at every vertex and has square \(320/c\). Its local projection onto the span of the double star is in the three-vector span above, by permuting equal-sized branch labels independently within either branch, and its products with those three vectors are \(1,A-1,B-1\). More directly the double star is a tree on \(A+B\) coordinate axes, with part sizes \(A,B\), so its center projection has square \(1/R=AB/(A+B)\). Bilinear Schur elimination gives the product of the projected \(W\) and the projected center as
\[
u=L+(k-L)\frac{R-1}{R}.
\]
The residual center therefore adds \((k-u)^2/(320/c-1/R)\) to the squared-norm lower bound for \(W\), since \(\langle W,g\rangle=k\). If the residual center square is zero, one must have \(u=k\), and if negative the shape is impossible.

Let \(T\) be the total marked triangles, \(T_H=\binom{A-1}{2}+\binom{B-1}{2}\) the all-high count, and \(Y=T-T_H-X\) the two-low count. Then \(\|W\|^2=3k+2Y\). The checker uses the [previous triangle and deficit identities](../2026-12-06-order-320-complete-bipartite-budgets/PROOF.md) for \(T\), the parity and budget on \(k\), and the lower bound on \(X\). In detail, write \(p\) for the high \(P\) diagonal, \(M\) for the mixed pairing upper bound, and \(J_0=b+c-2h-bc/320\). The high deficit equals \((A-1)[p-(A-2+J_0)]+(B-1)[p-(B-2+J_0)]-X\), and is at most \(ap-k(p-M)\). Also \(0\le Y\le\binom{k}{2}\) and \(2Y+X\le k\) times the mixed edge codegree cap. At each pair in an incident star the high-edge codegree cap minus its already-known \(A-2\) or \(B-2\) common highs bounds its common-low count. Multiplying these limits by \(A-1,B-1\) gives the two branch-sum upper bounds.

For each candidate pair \((A,B)\), the replay tests every integer branch-sum pair in these exact ranges. If all violate the projected norm bound or the triangle constraints, no such edge can occur in any of the bipartite bases, not only in a complete component. The resulting possible degrees in the 37/38 row all have smaller endpoint at most three. The ledger does not assert realizability for any surviving pair and does not exclude any full spectrum.

## Whole-component consequences

The exact surviving pairs in all four rows have smaller endpoint at most three, with smaller and larger degrees in disjoint ranges. In the first three rows all degrees in one connected base have the same parity, by the mixed-degree parity rule. In the fourth row the parity is opposite across each edge, so is uniform within each side.

In the 37/38 row, a three-host would require three distinct larger hosts each of degree at least 21. This gives at least 63 highs in its component, so the complement would have fewer than eleven highs and must be empty. There cannot be a fourth larger host (at least \(3\cdot21+11=74\) total degrees on that side), and exactly three larger hosts cannot have total degree 72 because their degrees are odd. Thus no three-host occurs. In the 45/46 row a three-host would require three larger hosts of degree at least 25, already exceeding the total 60 highs. Thus in both rows every smaller host has degree one or two; their uniform parity means these degrees cannot mix in one base.

In the 57/58 least-root-four row a three-host requires three larger hosts of degree at least 34. Such a component would have at least 102 of the 108 highs, so it must be the entire high graph (the remaining six would be too few for a separate component). A fourth larger host has degree at least 12 and is impossible. Thus the larger rosters in that case can only be \((34,36,38)\) or \((36,36,36)\), using the exact eligible neighbors of a three-host. This is a necessary restriction only.
