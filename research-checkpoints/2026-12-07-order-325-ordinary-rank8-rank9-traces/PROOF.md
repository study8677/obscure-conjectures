# Uniform fractional trace bounds for ordinary nonbipartite ranks eight and nine

Use the [ordinary coordinate and half-projection setup](../2026-12-07-order-325-nonbipartite-rank-caps/PROOF.md), [rank-nine residual argument](../2026-12-07-order-325-rank9-cap26/PROOF.md), and [compressed spectral frame trace](../2026-12-07-order-325-balanced-trace-budget/PROOF.md). For an ordinary nonbipartite rank \(r\) base, its common projection \(P_U\) is the all-half vector at the \(r\) sites, of squared norm \(r/4\). For a low projection \(y\), put \(s=y\cdot P_U\) and \(q=\|y\|^2\). An integral projection has \(q\ge2s\), because each integer coordinate \(z\) has \(z^2\ge z\). For a half projection with \(j\) negative sites in ranks eight and nine, each coordinate has magnitude \(1/2\) by the norm budget, giving
\[
q=r/4,\qquad 2s=r/2-j,\qquad 2s-q=r/4-j.
\]
Thus only very small negative sets can reduce the trace below twice the \(P_U\)-sum.

## Rank eight

The deficits \(2s-q\) are positive only at \(j=0,1\), respectively two and one. Their squared residual norms are one and their dots with \(P-P_U\) are \(-1\) and \(-1/2\), respectively. No such negative set can repeat, since duplicate norm-two projections force opposite residuals with the same nonzero common-vector dot. The singleton-negative residuals are mutually orthogonal: their projected dot for distinct labels is one, giving residual dot zero or minus one, with minus one forbidden by their common \(-1/2\) charge. Thus there are at most eight.

If an empty-negative half exists, its projection dot with every singleton-negative half is \(3/2\), hence its residual dot with each is \(-1/2\). There can be at most two singleton-negative halves in this case: three would leave residual squared norm \(1/4\) and require the remaining dot with \(P-P_U\) to be \(-7/4\). Even the larger outside squared budget \(65/7-2-3/4\) cannot afford this by Cauchy–Schwarz. Four would leave zero residual norm yet require a nonzero dot; more than four exceeds the squared norm. So the total deficit is always at most eight (at most four when the empty-negative type occurs).

## Rank nine

A half residual has squared norm \(3/4\) and dot \((2j-5)/4\) with \(P-P_U\). The only positive deficits are \(9/4,5/4,1/4\) for \(j=0,1,2\). Their negative sets cannot repeat because their ordinary projection dot with an identical copy is \(9/4\) and the residual dot is at least \(-3/4\). Write \(z,a,b\) for these three counts.

Distinct singleton-negative residuals dot to \(-1/4\); four would sum to zero despite their shared \(P-P_U\) dot \(-3/4\). Thus \(a\le3\). Distinct directions among pair-negative residuals also dot \(-1/4\), and equal residues can occur only on disjoint pairs. Four different directions would sum to zero despite their common \(P-P_U\) dot \(-1/4\). Thus there are at most three directions, each represented by at most four disjoint pairs, so \(b\le12\).

Every pair-negative set avoids every singleton-negative site, since a containment would force opposite residuals of incompatible \(P-P_U\) charges. Their residual cross dot is \(+1/4\): the alternative would again be opposite residuals, impossible. If \(a=3\), the sum of these three singleton residuals has norm squared \(3/4\) and dot \(-9/4\) with \(P-P_U\). Any pair residual would equal that sum (its dot with it is \(3/4\)), impossible by the charge. If \(a=2\), their sum \(u\) has norm squared one and every pair residual has dot \(1/2\) with \(u\). Distinct pair directions leave squared residual norm \(1/2\) after removing their projection along \(u\), with pair dot \(-1/2\) on those remainders. Three such remainders would have negative squared sum. Thus at most two pair directions, each with at most three disjoint pairs avoiding the two singleton sites, so \(b\le6\).

An empty-negative half (\(z=1\)) cannot coexist with singleton-negative halves, which would need opposite residual with incompatible charge. The empty-negative residual dots to \(-1/4\) with every pair-negative residual. If there were three distinct pair directions, their sum would have squared norm \(3/4\) and dot \(-3/4\) with the empty-negative residual, forcing that sum to be its negative. Their \(P-P_U\) dots sum to \(-3/4\), whereas the negative of the empty-negative residual has dot \(+5/4\). Thus \(z=1\) implies \(b\le8\).

The total positive deficit is at most \((9z+5a+b)/4\). For \(z=1\) it is at most \(17/4\). For \(z=0\) the cases \(a=0,1,2,3\) give upper bounds \(12/4,17/4,16/4,15/4\) respectively. Thus the uniform deficit cap is \(17/4\).

## Trace conversion

If the component has \(m\) highs, \(2\sum_{\rm lows}s=rM/2-2m\) from the full vertex sum \(M P\). Each high contributes two to the compressed trace and other high components are orthogonal. Thus the trace is at least \(rM/2\) minus the corresponding deficit bound, regardless of \(m\). The spectral trace identity is
\[
\operatorname{tr}(\Pi_U F)=9r+(M-14)t_U+(M-9)\frac{rM}{4\cdot325},
\quad t_U=\operatorname{tr}(\Pi_U\Pi_S).
\]
It gives the following lower bounds on \(t_U\):
\[
\begin{array}{c|cc}
 &32/33&36/37\\ \hline
r=8 &272/105&344/125\\
r=9 &1319/420&1643/500
\end{array}
\]
The \(t_U\)'s sum to at most the middle multiplicity, six in the second row. Twice the rank-nine lower bound exceeds six, and so does the sum of the rank-eight and rank-nine lower bounds in that row. Thus those pairs of components cannot coexist. The bounds are fractional resource costs, not integer dimensions, and no full-row exclusion is asserted.
