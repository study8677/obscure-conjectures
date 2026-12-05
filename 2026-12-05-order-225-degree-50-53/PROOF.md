# Attachment and ordinary triangle bounds

This order-225 candidate has 86 degree-53 highs, 139 degree-50
lows, and positive Laplacian roots 4,45,55 of multiplicities
2,71,151. The [host screen](../2026-12-05-orders-221-225-screens/PROOF.md)
gives a generalized-line representation with exactly two large
hosts of weight at most 45; every small base endpoint has weight
at most two. Every high belongs to exactly one large host, and
their weights add to 86, so each has weight between 41 and 45.

The high-edge codegree cap is 43; the high mixed degree k is at
most 14; the triangle count is (2175−3k)/2. For an ordinary
high of endpoint weights A≤2 and B, k=55−A−B. The
[order-220 bounds](../2026-12-05-order-220-degree-50-53/PROOF.md)
for the high-only, mixed one-low, and mixed two-low triangles
apply with edge codegree cap 43. The bounds are
binom(B−1,2)+binom(A−1,2)+(A−1),
(B−1)(46−B)+(A−1)k, and binom(k,2), respectively.
Their sum is strictly below the required triangle count for
all integer modes, so there are no ordinary highs.

An attachment-only host is a clique minus its perfect matching
of opposite pairs. Both weights are even, hence 42 and 44.
At an attached mark in a host of size B, the B−2 high
neighbors span exactly binom(B−2,2)−(B/2−1) edges, since
there are B/2−1 full opposite pairs within that neighborhood.
Each such neighbor shares B−4 highs with the mark, allowing
at most 43−(B−4) common lows. Thus the sum of all three
triangle types is at most
$$
\binom{B-2}{2}-(B/2-1)+(B-2)(47-B)+\binom{55-B}{2}.
$$
This falls short by 30 and 50 respectively, excluding the
attachment-only possibility and hence the spectrum.
