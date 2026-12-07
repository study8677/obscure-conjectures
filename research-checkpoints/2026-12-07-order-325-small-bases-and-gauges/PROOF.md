# Small bases and sparse gauges in the order-325 rows

Use the [order-325 parity and degree caps](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md). In both rows the ordinary base degrees have uniform parity, the induced high-neighbor count is even at every graph vertex, and highs have at least six high neighbors. Low squared norm is three. Use also the [site-pair bound](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md): a same-side pair of which one has degree at least ten has at most one common neighbor.

## Sides of size two or three

For a two-site side, if the base is all odd then every opposite site has degree one, making connectivity impossible. If it is all even, every opposite site has degree two and the base is (K_{2,b}) for even b. The two sites have b common neighbors; the pair bound excludes b≥10. The high-induced degree is b, so b≥6, leaving only (K_{2,6}) and (K_{2,8}).

If a side has size three and degrees are all even, each opposite site has degree two. A site of degree at least ten on the three-site side would share its neighbors with the two other sites; by the pair bound at most two such neighbors are possible. Hence those three sites have degrees at most eight and the total order of the high component is at most 24.

For an all-odd base with a three-site side, every opposite site has degree one or three. A degree-three site is needed for connectivity. If some site on the three-site side has degree at least ten, two degree-three opposite sites would give it two common neighbors with the others. Thus there is exactly one degree-three site in this case and all others are leaves. If no large site occurs, the three-site degree sum is at most 27 instead.

## All-odd ordinary bases on at least 37 sites have at most two nonzero integer marks per low

Let v be the total number of sites of an ordinary bipartite base, with sign vector s that is +1 on one side and −1 on the other. Its high span in site coordinates is the orthogonal complement of s. Connectivity and the integer edge bits imply that any projected low has integral coordinates modulo an alternating shift along s. Thus write it as (z-(T/v)s) for an integer vector z and (T=zcdot s). Choose the alternating integer shift in z that makes (|T|≤v/2). The projection has squared norm
[
 m-T^2/v≤3,qquad m=sum_i z_i^2.
]
Each coordinate of the projection has absolute value at least (|T|/v), since an integer is shifted by at most one half. Hence (T^2/v≤3), giving (m≤6). Also (|T|≤sum_i|z_i|≤m≤6), so (m≤3+36/v<4) for (v≥37). Thus there are at most three raw marks, each ±1.

If the base is all odd and there were three marks, then its sum of low-high adjacency bits would be odd: it is (sum_i d_i z_i) because the shift cancels on every edge, and every base degree (d_i) is odd. But the remaining squared norm is (T^2/v≤9/v<1/2) in the three-mark case. It cannot support any adjacency to outside highs, which are orthogonal to the component and have norm squared two. The full high-neighbor count would be odd, contrary to the cubic parity rule. This proves the two-mark bound.

## Low patterns on the ordinary complete base K9,9

The adjacency bits of a low on an ordinary complete base are additively separable as row plus column coordinates. If both sides varied, each variation would have range at least one as a nonzero difference of bits, yielding edge-bit range at least two; impossible. Thus a low touching (K_{9,9}) chooses k full rows or k full columns. The all-one pattern cannot occur (it exceeds the low degree). As the low degree is at most 36, one has k≤4. The squared projection norm k−k²/18 is above three at k=4, so k≤3.

If k=3, the low has 27 high neighbors there, an odd number, and squared residual exactly (1/2). To make its full high-neighbor count even, there must be an outside adjacency. Equality in Cauchy–Schwarz would force the residual to be g/2 for some outside high g. Since g has a high neighbor, also outside this component, the low's dot with that neighbor would be 1/2, impossible. So only one or two selected sites occur.

In the 32/33 row each row-pair is selected by at most one low, since two such lows would share eighteen highs, above the adjacent low-pair allowance of 17. The same pair restriction holds for columns. Each high induced degree is sixteen and full degree 33, so the row- and column-selection counts sum to seventeen at every position, forcing constant counts r,c on the two sides with (r+c=17). Summing the selected-site counts gives (9(r+c)=153). At most (inom92+inom92=72) of the lows choose a pair; hence at least 81 distinct lows are needed, of which at least nine choose a single site. Each such single-site low must also touch an outside high by the evenness rule.

These constraints do not exclude either full order-325 spectral row.
