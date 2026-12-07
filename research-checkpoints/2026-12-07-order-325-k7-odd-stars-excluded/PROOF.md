# A complete ordinary \(K_7\) plus only odd stars is impossible in degree 36/37

Use the [spectral trace identity](../2026-12-07-order-325-balanced-trace-budget/PROOF.md), [odd site cap 13](../2026-12-07-order-325-odd-hubs-cap13/PROOF.md), and [325 common-neighbor and parity bounds](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md). Here all high vertices have degree \(H=37\), there are 84 highs, and the frame eigenvalues are \(9,34,39\), with middle multiplicity six. The squared projection budget of the common vector \(P\) is \(25/3\).

Consider the profile with a complete ordinary nonbipartite \(K_7\) base and only ordinary odd stars elsewhere. The \(K_7\) base accounts for 21 highs and has squared \(P\) projection \(7/4\). A star with \(s\) edges accounts for a high clique of size \(s\), rank \(s\), and squared \(P\) projection \(s/(s+1)\). The minimum induced high degree six and odd site cap 13 give \(s\in\{7,9,11,13\}\). Their sizes sum to 63, so the number of stars is odd, at least five, and at most seven (nine would already cost \(7/4+9\cdot7/8>25/3\)). If there are five, their sizes must be \(11,13,13,13,13\). Thus the squared \(P\) budget outside all high spans is exactly \(41/21\) in the five-star case, and at most \(11/24\) in the seven-star case.

## Low projections on the complete base

A half-integral low on the \(K_7\) base has ordinary norm squared \(7/4\), all coordinates \(\pm1/2\), and at most one negative site. It touches 21 or 15 highs in the component. The full high count is even, requiring at least one outside star. Its residual squared norm after the \(K_7\) span is \(5/4\). Touching \(b>0\) highs within a star of size \(s\) costs \(b-b^2/(s+1)\ge s/(s+1)\ge7/8\), by the clique Gram matrix \(I+J\). Hence it touches just one star, and the count \(b\) there must be odd. If \(3\le b\le s-2\), this cost is at least \(3-9/(s+1)\ge15/8>5/4\), so \(b=1\) or \(b=s\). In either case the residual squared norm outside all high spans is \(5/4-s/(s+1)\le3/8\). The star projection's \(P\) dot is \(b/(s+1)\).

For \(b=s\), even a singleton-negative half already has a dot of at least \(5/4+7/8\) with the parts of \(P\) in the high spans. The magnitude of the outside dot needed to reach one is at least \(9/8\); its square exceeds \((3/8)(41/21)\), so this cannot occur. For \(b=1\) and no negative site, the required outside magnitude is \(3/4+1/(s+1)\). Its square exceeds \((5/4-s/(s+1))(41/21)\) at \(s=11,13\) (the five-star case), and exceeds \((3/8)(11/24)\) in the seven-star case. Thus all half lows have one negative site and one marked high in one outside star.

There cannot be two half lows with the same negative site. Their \(K_7\) projection dot would be \(7/4\). Their star projection dot is at least \(-1/8\): it is zero for different stars, or at least \(-1/(s+1)\) from the inverse clique Gram matrix if the same star. The dot of residuals off all highs is at least \(-3/8\), so their full dot is at least \(5/4>1\). Hence there are at most seven half lows. Other low projections on the complete base consist of zero or one positive ordinary mark: a negative mark would force all six neighbors to be positive, two positives are forbidden by the complete base, and three signed unit marks exhaust the norm while giving a noninteger common-vector dot.

## Trace budgets

Let \(a\) be the number of one-mark integral lows on the \(K_7\) span, and \(h\) the number of half lows there. The signed sum of the seven site coordinates over all lows is \(7(39/2-6)=189/2\); here each high contributes to one of the six incidences at each site. Thus \(a+(5/2)h=189/2\). The compressed frame trace on the \(K_7\) span is at least
\[
2\cdot21+a+\tfrac74 h=42+\tfrac{189}{2}-\tfrac34 h\ \ge\ 525/4.
\]
For any high component of rank \(r\) and squared \(P\) projection \(C_U\), this trace is \(9r+25t_U+30 C_U/(25/3)\), where \(t_U\) is the trace of the product of the component and middle-eigenspace projections. The \(t_U\)'s sum to at most six. The complete base thus requires \(t_U\ge1239/500\).

For a star of size \(s\), let \(b_w\) denote its number of high neighbors at each low. Then \(\sum_w b_w=s(H-s+1)\). Two distinct highs of the star share \(s-2\) highs and at most \(H-9\) neighbors in total, so \(\sum_w\binom{b_w}{2}\le(H-s-7)\binom s2\). Hence its compressed trace is at least
\[
2s+\sum_w\left(b_w-\frac{b_w^2}{s+1}\right)
\ \ge\ 2s+\frac{s^2(H-s+1)-2(H-s-7)\binom s2}{s+1}.
\]
The corresponding \(t_U\) lower bounds for sizes \(7,9,11,13\) are respectively \(679/1000,873/1250,1067/1500,1261/1750\). In the five-star case their sum together with the complete base bound exceeds six; in the seven-star case use seven times the smallest, again exceeding six. Both violate the middle-eigenspace dimension bound. This excludes the stated profiles, not the entire spectral row.
