# Order 306: twelve rows reduced to two

The [rank-one screen](../2026-12-06-orders-302-306-rank-one/PROOF.md) leaves twelve rows. The earlier [marked-high cut test](../2026-12-06-orders-297-300-marked-high-exclusions/PROOF.md) applies to the rows with largest root exactly two above the higher degree, once their high population exceeds 36. It excludes six of these twelve, as documented row by row in [marked.json](certificates/marked.json). A failed or inapplicable test is not taken as an exclusion.

Four more rows are excluded by the [integral frame and maximum basis tools](../2026-12-06-order-304-three-small-rank/PROOF.md). The degree-73/75 rank-two row has no opposite-type dot product code on any permissible maximum low basis. For degree 47/49 with least root 6, the maximum unrestricted rank-three basis yields 900 cases, all excluded by exact moment certificates. At 56/57 a maximum rank-three low basis yields 338 cases, all excluded. At 62/63 a maximum high basis yields four cases, three excluded by the same exact witness replay, and one excluded by the second-moment congruence below. The replay does not use a numerical optimizer.

## Last rank-two basis at degrees 62/63

The basis Gram is \(\begin{pmatrix}16&-8\\-8&16\end{pmatrix}\); the scaled frame constant is 2394 and the high population is 294. The admissible high codes are the three opposite pairs with representatives \((16,-8),(-8,16),(8,8)\). The pair-compatibility graph on the twelve low codes has three components of size four, so all twelve low vertices must choose their codes from a single such component (with repetition possible). This component separation and the high code list are checked directly on the regenerated first basis.

Write \(X,Y,Z\) for the sums of \(x^2,y^2,xy\) among the twelve low codes. For high axis totals \(N_1,N_2,N_3\) on the three opposite pairs, the analogous high sums are \(64(294)+192N_1,\ 64(294)+192N_2,\ -128(294)+192N_3\). The full second moments equal 2394 times the entries of the basis Gram. Therefore all three of \(2394(16)-X-64(294)\), \(2394(16)-Y-64(294)\), and \(-2394(8)-Z+128(294)\) must be divisible by 192. Exact enumeration of the 1,365 permitted low multisets leaves no case satisfying these integer conditions.

Thus the only surviving order-306 rows are degree pair 46/49, roots 3, 42, 51, and degree pair 47/49, roots 4, 42, 51. The order is not yet excluded.
