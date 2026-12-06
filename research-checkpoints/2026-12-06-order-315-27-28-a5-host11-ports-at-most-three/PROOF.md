# At most three weight-three ports at an eleven-high host

Use the [host cap and roster](../2026-12-06-order-315-27-28-a5-hostcap11/PROOF.md). A weight-11 clique of highs has other-port weights one or three (mixed degrees 18 and 16), and zero common external labels. Write \(P\) for the least-root Gram used previously, with high norm square 12, low norm square seven, and \(LP=5P\).

First all eleven clique vertices have the same \(P\)-vector. For a high \(x\) define \(D_x=\sum_{y\ne x\ {\rm in\ clique}}(12-P_{xy})\) and \(m_x=\sum_{\rm mixed\ neighbors}(9-P_{xy})\). They are nonnegative. Because the \(P\)-neighbor sum is 276, and at each weight-three port an outside neighbor contributes at most \(1+16-7=10\), we have \(D_x+m_x\le6\) for weight one and at most eight for weight three. Suppose \(p_x\ne p_y\) for clique vertices \(x,y\), so \(P_{xy}=12-\delta,\ \delta\ge1\). The two cannot both pair by nine with a low vector: \(18^2\le7\|p_x+p_y\|^2\le7(48-2)<18^2\) would result. Their common-low count is \(10-\delta\) (nine common highs in the clique and none outside). Thus \(m_x+m_y\ge10-\delta\), implying \(D_x+D_y-\delta\le6\). But the pair itself contributes \(2\delta\) to \(D_x+D_y\), and each of the other nine clique members differs from at least one of the two \(P\)-vectors and contributes at least one. This yields \(D_x+D_y-\delta\ge10\), impossible.

Write \(r\) for the number of neighbors an outside vertex has in the clique and \(x\) for its dot with the common \(P\)-vector. A low cannot have \(r=6\): its projected squared norm is already three in the \(Q\) high span, and its dot with the full \(Q\)-center there is \(r/12=1/2\), not one. If there is any outside high neighbor, then \(r=5,7\) are impossible as well. For either of those sizes the low has residual squared norm \(1/12\) off the clique span. One can extend to twelve orthonormal axes with clique vectors \(e_0+e_i\) on which that low is \((1/2,\pm1/2,\ldots,\pm1/2)\) and has no further residual; choosing the sign of the added direction effects this representation. Any outside high hits exactly one clique high, say \(i\), so its projected coordinates in these axes have the form \(a\) at the host and \(\delta_{ij}-a\) at the leaves. Norm square at most two implies \(1-2a+12a^2\le2\), hence \(|a|<1/2\). Its dot to the low would be \(\pm1/2+(6-r)a\), strictly between zero and one or strictly between minus one and zero. This contradicts the zero-one \(Q\) pairings.

Let \(t\) be the number of weight-three ports. There are exactly \(2t\) outside highs with \(r=1\), and none with \(r>1\), since every clique high has zero common external labels. The others have \(r=0\). We only need exclude \(t\ge4\), so lows cannot have sizes 5, 6 or 7. For a low with \(r<11\), any missed high shares at least \(r\) neighbors with it, giving \(x\ge r-2\) by the mixed nonedge \(P\)-formula. If \(r=11\), use a neighbor sharing ten clique highs to get \(x\ge4\). All lows have \(x\le9\). An outside high with \(r=0\) has \(-2\le x\le12\) by codegree and Cauchy. An outside high with \(r=1\) shares at least its attached clique neighbor with each of the other clique highs, so \(x\ge-1\); its adjacency compensating at the weight-three port gives \(x\le10\).

For each outside vertex, the feature vector is
\[
 (\mathbf1_{\rm low},\mathbf1_{\rm high},r\mathbf1_{\rm low},r^2\mathbf1_{\rm low},r\mathbf1_{\rm high},rx,x,x^2).
\]
Its count sum across vertices must be
\[
 b(t)=(196,108,198-2t,1298-2t,2t,1716,-132,3216).
\]
Indeed there are \(11\cdot18=198\) incidences from the clique to outside. All pairs of its highs share ten lows, giving the low \(r^2\) moment. Each high has outside \(P\)-neighbor sum \(276-10\cdot12=156\). Finally \(P\mathbf1=0\), \(P^2=400P\) give the last two moments after removing all eleven highs.

The replay checks the integer separator \((32,32,60,55,-16,-80,48,16)\). It pairs nonnegatively with every allowed feature, yet negatively with \(b(t)\) for all \(t\ge4\): at four it gives \(-210\), decreasing by 262 per additional port. Hence at most three of the eleven highs can have other-port weight three. The host and full spectral row are not ruled out.
