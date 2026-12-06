# Excluding all order-308 spectral rows

The [spectral and rank-one screens](../2026-12-06-orders-307-310-rank-one/PROOF.md) leave eight rows. The [marked high test](../2026-12-06-orders-297-300-marked-high-exclusions/PROOF.md) excludes degree pairs 19/20, 41/42 and 70/75. The integer replay records the local exclusions for these rows; an inapplicable or unsuccessful marked test does not count as an exclusion.

Use the [integer frame basis method](../2026-12-06-order-304-three-small-rank/PROOF.md) for the remaining five rows. In each the high frame trace exceeds \((r-1)S\), so a maximum Gram-determinant basis can be chosen among high vectors, with the trace lower bound used in the replay. For the rank-two rows 81/82, 82/86, 84/85 and 96/97, the code enumeration respectively has seven, four, zero and two bases. The nonempty cases all have exact moment contradictions. The rank-three 18/19 row has fourteen bases, of which thirteen are closed by exact numerical witnesses (integer coefficients, not a floating-point test). The fifth basis remains for the following arithmetic argument.

## The remaining cube frame

The final candidate has 206 highs of norm square three, 102 lows of norm square one, and frame constant \(S=240\). The basis Gram has all diagonal entries three and off-diagonal entries minus one. Realize the basis in orthonormal coordinates as \((1,1,1),(1,-1,-1),(-1,1,-1)\). The exact surviving code list is the set of basis dot products of the eight cube corners on highs, and of the six signed unit coordinate vectors on lows. The replay checks both equalities from the code list.

The full frame operator is \(240I\). In these coordinates its three off-diagonal entries must vanish. Each low has only one nonzero coordinate and contributes zero to all three entries. A high cube corner \((x,y,z)\) contributes \((xy,xz,yz)\), one of four sign triples; distinct triples have dot product \(-1\), and each has norm square three. The three moment equations say that the weighted sum of the four triples is zero, with nonnegative integer weights summing to 206. Taking a dot product with each fixed triple gives four times its multiplicity minus 206. All four multiplicities would therefore equal \(206/4=103/2\), impossible.

No order-308 row survives. Since order 309 has no spectral candidates, the consecutive minimum advances to 310. This does not resolve the general existence question.
