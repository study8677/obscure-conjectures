# Necessary spectra and exact integral sign rules

The [previous spectral method](../2026-12-06-orders-291-295-screens/PROOF.md) gives identical rosters by degree-first and root-first enumeration. Order counts before the rank-one check are 15, 18, 8, 1 and 76. As in the [rank-one projector identity](../2026-12-06-order-282-final-exclusion/PROOF.md), let A and B be the rescaled projector diagonals at lows and highs, respectively, and t the product of the two larger eigenvalues.

If the mixed product AB is not an integer square, exact rank one is impossible. Also, the signs of all highs agree if t−B is not divisible by the order n: opposite highs would require the corresponding integer projector numerator −B to be congruent to −t modulo n. They also agree if B>t and twice the larger possible minimum sign-class size ceil(H/2) exceeds the smallest positive eigenvalue, by the opposite-high edge argument. When all highs agree and A=0, the coordinates cannot sum to zero. When A>0, zero sum forces the signed difference of the low counts to have magnitude H·sqrt(AB)/A, an integer at most n−H with the same parity as n−H. All checks are exact.

The residual counts are 3, 12, 0, 1 and 61, so order 298 is excluded. These are necessary-spectrum tests, not explicit graph existence claims for the remaining rows.
