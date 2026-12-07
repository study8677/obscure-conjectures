# Fractional trace lower bounds in ordinary nonbipartite ranks 5, 6 and 7

Use the [rank-eight and rank-nine trace setup](../2026-12-07-order-325-ordinary-rank8-rank9-traces/PROOF.md). For an ordinary rank \(r\) base its common projection is the all-halves vector, squared norm \(r/4\). A low's ordinary projection has squared norm \(q\) and common-vector dot \(s\). Its deficit \(2s-q\) is nonpositive for integral projections. For a half projection in ranks five to seven all coordinates are \(\pm1/2\): one coordinate of magnitude \(3/2\) would add two to at least \(5/4\), exceeding the squared norm three. With \(j\) negative sites its deficit is \(r/4-j\), positive only for \(j=0,1\). Its residual norm squared is \(3-r/4\) and its residual dot with the outside common vector is \(1-r/4+j/2\).

For a fixed negative set, suppose \(n\) half lows have this same projection. Each pair of their residuals dots to at most \(1-r/4\), since their ordinary projection has squared norm \(r/4\) and the full dot is a bit. Their residual sum has squared norm at most
\[
n(3-r/4)+n(n-1)(1-r/4)=n(2+n(1-r/4)).
\]
At equality zero, a nonzero residual dot with the outside common vector forbids such a count.

- At rank five, a fixed negative set occurs at most seven times: the squared norm bound is \(n(2-n/4)\), and at \(n=8\) the sum would vanish, while each residual dot is \(-1/4\) or \(+1/4\) for \(j=0,1\). The deficit upper bound is \(7\cdot(5/4)+5\cdot7\cdot(1/4)=35/2\).
- At rank six, the bound is \(n(2-n/2)\), so there are at most three empty-negative halves (nonzero residual dot) and at most four per singleton negative set. The deficit upper bound is \(3\cdot(3/2)+6\cdot4\cdot(1/2)=33/2\).
- At rank seven, the bound is \(n(2-3n/4)\), so there are at most two per fixed empty or singleton negative set. The deficit upper bound is \(2\cdot(7/4)+7\cdot2\cdot(3/4)=14\).

The total vertex sum is \(M P\), so the high trace plus twice the low projection-common dot sum is \(rM/2\); the high count cancels. Thus the compressed trace is at least \(rM/2\) minus the indicated deficit. Subtract the \(9r\) and \((M-9)(r/4)M/325\) terms in the spectral trace identity and divide by \(M-14\). This gives the following lower bounds on the fractional middle trace:
\[
\begin{array}{c|cc}
\text{rank}&32/33&36/37\\ \hline
5&43/42&61/50\\
6&101/70&411/250\\
7&29/15&266/125
\end{array}
\]
There are no ordinary nonbipartite components of ranks below five in these rows: on at most four sites a base edge has at most four other high neighbors, below the required six. The fractional middle traces of mutually orthogonal components sum to at most the row multiplicity, seven or six.
