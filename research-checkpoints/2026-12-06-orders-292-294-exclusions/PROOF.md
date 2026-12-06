# Exact cut and rank-one checks at orders 292 and 294

The [necessary screens](../2026-12-06-orders-291-295-screens/PROOF.md) leave one spectrum at 292 and 29 at 294. The [marked-high method](../2026-12-06-order-243-seventeen-cut-exclusions/PROOF.md) excludes the only order-292 row (degrees 76/82) and 13 rows at 294. The stored ledger lists exactly the 14 rows excluded this way.

At order 294, the rank-one row with degrees 46/47 has eigenvalues 12, 33, and 49 and 28 high vertices. The least-root projector yields coordinate magnitudes 1 and 3 up to scaling, and all highs share one sign by the [rank-one sign argument](../2026-12-06-order-282-final-exclusion/PROOF.md): the high numerator diagonal 3969 exceeds the product 1617 of the larger eigenvalues; if both high signs occur, all opposite highs would be adjacent, forcing each sign class to have at most six vertices in the 12-eigenequation. With positive highs, zero sum forces 91 positive and 175 negative lows.

Let E count edges from highs to negative lows. The 12-eigenequation at a negative low gives 2u+v=6 for its degree u into highs and v into positive lows. At a high it gives p+2q=18 for its degrees into positive and negative lows, respectively. The other crossing edge totals are therefore 1050−2E between low signs and 504−2E between highs and positive lows.

Take a vector with entries 325 on highs, −200 on positive lows, and 52 on negative lows. It is orthogonal to both the constant and the 12-eigenvector, so its Rayleigh quotient is at least 33. Its quotient is affine in E with negative slope (sum the squared coordinate differences weighted by the three crossing edge counts). Since E≥0, the quotient is at most its intercept 378/13, which is below 33. This excludes the fourteenth order-294 row.
