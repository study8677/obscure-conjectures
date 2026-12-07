# Sharper petal bounds in the degree-40/43 row

In this row the low squared norm is five and the least positive frame eigenvalue is nine. A petal component needs at least 28 strictly half-integral low projections by the [twin-difference bound](../2026-12-07-order-324-40-43-large-nonstar-base/PROOF.md), which also excludes rank above 20. When the owner side has size one its rank is already at most 17. We improve the order bound from 32 to 30 in that case, and separately bound the rank by 14 when there are at least two actual owners.

For n signs let K_j(d) be the sum of character products over j-element coordinate sets for two words at distance d, namely the sum over i of (−1)^i binom(d,i)binom(n−d,j−i). The ordered sum of this kernel over all pairs of words is nonnegative because each character contributes a squared sum. If the words carry unit vectors u, multiplication by their dot s gives the squared norm of corresponding character-vector sums, and s² similarly gives squared tensor sums. Products over disjoint sign groups are allowed by the same argument. A kernel with nonnegative total sum, diagonal A and distinct-pair bound −B>−∞ with B>0 implies M≤1+A/B for M words. Terms whose full ordered sum is zero may be added with either sign, but their diagonal contributions are still included.

## Owner-side size one: at most 30 high vertices

At rank 17 any half-integral projection has coordinates ±1/2, including a fixed +1/2 at the owner, since a larger magnitude would exceed the low norm five. Its residual squared norm is 3/4 and its dot with the outside part of P is 1/2. That outside part has squared norm 31/5 because the component cost is one. Remove the common projection onto it (squared norm 5/124) and normalize the remaining residual to a unit vector. For a pair with full low dot g∈{0,1} and projected sign distance d after the fixed owner is removed, the unit residual dot is
`s=[124g−31(17−2d)−5]/88`.
With K_j at length 16, the kernel 4K₂+s(7K₁+7K₁₅+6K₁₆) has diagonal 710 and distinct-pair maximum −2232/88 over |s|≤1. Thus M<29 and so exactly M=28.

For every private axis e the frame Rayleigh quotient is 2+M/4=9: the two petal highs contribute 2e and only half-integral lows have nonzero private coordinate. The least positive eigenvalue is nine, so each such axis is a nine-eigenvector. Comparing the owner coordinate in Fe shows the sum of its private signs is zero; comparing any other projected coordinate shows the sum of their sign products is zero; comparing the residual shows the private-sign-weighted sum of residuals is zero. The latter remains true after removing the common projection to the outside part of P, since the private-sign sum is zero.

With owner side size one and t opposite ordinary sites, the rank-17 component has 16−t petals; its order is at most 32−t. It is enough to exclude t=0 and t=1.

- If t=0 all sixteen nonowner projected signs are private. The ordered sums of K₁ and sK₁ vanish by the eigenvector identities above. Use 31(K₂+K₁₆)+(88s−26)K₁. The full diagonal is 4743 and the distinct-pair cap is −217, giving M≤160/7<28.
- If t=1, let w be the product of the two signs on the sole ordinary opposite coordinate, and let K_j refer to the remaining fifteen private signs. The ordered sums of K₁, sK₁ and wK₁ vanish by the same sign and vector identities. The kernel
  `sw+(3s−1+w)K₁+K₂+s(1+w)K₁₅`
  has nonnegative total ordered sum. Its full diagonal is 153. For a private distance d and ordinary disagreement f∈{0,1}, take w=(−1)^f and use the formula for s with distance d+f. The maximum off-diagonal is −131/22, so M≤3497/131<28.

This leaves order at most 30, including all ranks at most 16. It does not claim that every rank-17 owner-side-one component is excluded.

## Two actual owners: rank at most fourteen

At ranks 15–19 a half-integral low again consists of signs in its projected coordinates. Delete the two fixed +1/2 signs at the chosen owners. The remaining sign words have length r−2. Normalize the outside vectors, whose squared norm is (20−r)/4, so their paired dot is s=(4g−r+2d)/(20−r). The following exact kernels apply:

| Rank | Kernel | Diagonal | Off-diagonal cap |
|---:|---|---:|---:|
| 15 | 5K₂+K₁₂+20sK₁ | 663 | −25 |
| 16 | 11K₂+2K₁₂+36sK₁+8s²K₁₄ | 1695 | −65 |
| 17 | K₂+3s(K₁+K₁₅) | 153 | −7 |
| 18 | K₂+K₁₆+2sK₁ | 153 | −7 |
| 19 | K₂+K₁₆ | 153 | −7 |

Both independent checks enumerate the permitted d,g pairs with |s|≤1 and clear denominators. Each bound forces M<28. At rank 20 the residual is zero; the length-18 words have distance eight or ten, so K₂ has diagonal 153 and off-diagonal −7 and again gives M<28. This excludes ranks 15–20 when there are at least two owners.
