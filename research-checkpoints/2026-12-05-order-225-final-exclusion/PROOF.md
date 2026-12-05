# Exclusion of the 121-low / 104-high rank-four row

The degree pair is 36/37, the positive roots are 5, 30 and 39 of multiplicities 4, 44 and 176, respectively, and the high population is 104. In the least-root Gram frame of the [prior rank-four proof](../2026-12-05-order-225-first-rank-four/PROOF.md), take scale five, norms 64 and 89, and frame constant S=4250. A distinct pair entry is 5(w−(d+e−69)ε)−26, with codegree w and adjacency indicator ε; the three lower entry bounds are −41, −46 and −51. The residue, positive definiteness, square-class determinant test, and norm constraints follow exactly as in that proof.

The high contribution to the frame has trace 104·89=9256. Choose a maximum-volume Gram basis among the four-element subsets with at least three highs. Its determinant is at least the integer ceiling of S³(9256−2S)/(2(C(104,4)+121 C(104,3))), namely 1089541. This is the high-marked variant of the determinant-mass argument. In replacing a column of the basis, use the absolute coordinate bound only if the replacement keeps at least three highs.

The exact Gram enumeration produces 174215 bases. Pair tests, mandatory populations and capacities, and finite-field column-span tests discard all but 42886. The certificate for each remaining basis is an incompatibility branch tree with exact integer separation at its leaves (on the moment system or on the system augmented by mandatory basis adjacency equations and count caps). The replay regenerates the exact finite inputs, checks the complete ID coverage, and verifies each branch and leaf without its search heuristic.

## Coverage of the order-225 roster

The [arithmetic and local roster](../../2026-12-05-orders-221-225-screens/PROOF.md) leaves thirteen rows. The high-degree 50/53 calculation handles one, the [corrected rank-two verification](../2026-12-05-order-225-rank-two-corrected/PROOF.md) handles three, the [six-exclusion checkpoint](../2026-12-05-order-225-six-exclusions/PROOF.md) handles six, and the first, [second](../2026-12-05-order-225-second-rank-four/PROOF.md), and present rank-four checks handle one each. This finite result does not exclude all higher orders.
