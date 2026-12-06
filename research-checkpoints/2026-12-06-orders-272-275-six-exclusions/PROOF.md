# Mixed-cut and rank-one obstructions at orders 272–275

The [arithmetic screen](../2026-12-06-orders-271-275-screens/PROOF.md) leaves two candidates at order 272, seven at 273 and four at 275. The [exact cut method](../2026-12-06-order-243-seventeen-cut-exclusions/PROOF.md) excludes both at 272, two at 273, and one at 275. For each marked high the ledger excludes exceptions and attachments and checks every ordinary mode using its triangle and projector deficit bounds. Thus order 272 is completely excluded.

## Order 273, degrees 84/87

For roots 3,78,91 and 248 highs, the least-root projector Gram has squared norms 16 and 25. Hence each vertex has a signed coordinate of magnitude four (low) or five (high). The signed coordinates sum to zero. Both high signs occur: 248·5 exceeds 25·4.

For any high, let X be its count of opposite-sign high neighbors and U,V its same-sign and opposite-sign low neighbors. Its signed eigenequation is 10X+U+9V=15. There are three nonnegative integer solutions: (0,15,0),(0,6,1),(1,5,0). If two opposite highs are adjacent, each has X=1 and no opposite-sign low neighbors. They cannot have a common high neighbor either, since each already has its unique opposite high neighbor. Thus their common-neighbor count would be zero, but the Gram codegree formula requires six. No opposite-sign high pair is adjacent, and their nonedge codegree is exactly one.

Let B be the total number of edges from high to opposite-sign low, and let E count opposite-sign low-low edges. The high equations, summed over all highs, give total same-sign high-low edges 15·248−9B. The low eigenvector equations summed after orienting each low by its sign give minus this same-sign total plus 9B+16E=12·25. Hence 9B+8E=2010. At a low let m,p,s be opposite-high, same-high and opposite-low neighbor counts. Its signed eigenequation gives p=9m+8s−12, its degree gives 10m+9s≤96 and thus m≤9. So B≤225, and the exact congruence and nonnegative E give B≤218.

Every pair of opposite highs must have one common low. A low contributes mp to this count. The nine-integer-neighbor check in the ledger verifies mp≤621−50(9−m) for m=0 through 9, using the largest allowed s. Hence the total count is at most 25·621−50(225−218)=15175. The high-sign imbalance is 4r and the low-sign imbalance −5r for odd r, by the zero-sum relation and the 25 lows. Each high requires at least five same-sign low neighbors, ruling out |r|=5 and leaving |r|=1 or 3. There are therefore at least (124−6)(124+6)=15340 opposite high pairs, a contradiction.
