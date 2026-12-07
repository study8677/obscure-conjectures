# Orders 27 and 28 at minimum exceptional E8 cost in the order-325 rows

Use the [exceptional dual-cost and E8 root section](../2026-12-07-order-324-31-34-odd-component-efficiency/PROOF.md). At rank eight and minimum projection cost two the vector P is an E8 root, and the 56 roots having (Pcdot r=1) occur in complementary pairs (r,P-r) with dot −1. A high component can select at most one from each pair. Both order-325 rows require even high-induced degrees; the low squared norm is three and the high-induced minimum degree is six, by the [325 parity and degree bounds](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md).

## Twenty-seven highs imply rank seven, not eight

Fix the unused pair and select a canonical member of each of the other 27 pairs. Changing one selected member toggles adjacency to each other selected root: the two inner products sum to one and are zero and one. Simultaneously changing both members of any pair of selected vertices preserves their mutual adjacency. Thus if (p_i) is the initial degree parity and (t_i) records a change, the final degree parity is (p_i+t_i+sum_j t_j) modulo two (because the order is odd). The only two all-even orientations are obtained by changing exactly the initially odd sites, or their complementary set. The parity sum of a graph is zero, so both prescriptions work. They have identical Gram matrices by global complementary reversal.

The exact E8 script represents P by the first-two-coordinate root ((1,1,0,ldots,0)) (doubled coordinates in the implementation). For each unused pair it applies the parity prescription and verifies that the Gram matrix G has row sum 18 and (G^2=6G+8J). Consequently its nonzero eigenvalues are 18 once and 6 on the remaining positive space; the trace (54) gives rank seven. Therefore no such 27-high component has rank eight.

## Twenty-eight highs imply degree twelve

A 28-high component selects one root from each pair. Write (x_i=r_i-P/2), so (x_iperp P) and each complementary change negates x_i. The independent root arithmetic checks the following identities for every vector w perpendicular to P, by verifying the polynomial coefficients in its seven free coordinates:
[
 sum_i (wcdot x_i)^2=6|w|^2,qquad
 sum_i (wcdot x_i)^4=3|w|^4.
]
These identities do not depend on the chosen orientation of the pairs, since both moments are even.

For any low projection (y=(s/2)P+w) write (s=ycdot P), (t=|w|^2), and k for the number of its high neighbors in this component. The 28 centered evaluations are (1-s/2) at the k selected positions and (-s/2) otherwise. The second moment gives (6t=7s^2+k(1-s)). The fourth moment after eliminating t gives
[
28s^4-8ks^3+(k^2-4k)s^2+(-2k^2+24k)s+k^2-12k=0.
]
The component has rank eight, so a basis of eight selected roots gives invertible integer Gram matrix; the low's bit evaluations give rational projection coefficients and hence rational s. The replay enumerates all rational roots by the rational-root divisibility test, with (0≤k≤28), (t≥0) and (t+s^2/2≤3). All admissible types satisfy (k≥14s), except (k=1,s=1/2,|y|^2=1/2). In that exception y is exactly half the lone adjacent high: equality in Cauchy–Schwarz forces this from their dot one. That high has another high neighbor in its component, so y would pair to (1/2) with it. Hence the exception is impossible.

Let (U=sum_i x_i), and (M=35) or 39. The full graph sum projected into the component span is MP, so the low s-values sum to (2M-28). The 28-high Gram sum is (14P+U), whose squared norm is (392+|U|^2). The sum of high-induced degrees in the component equals its squared Gram sum minus 56, namely (336+|U|^2). Thus all low k-values sum to (28(M-2)-336-|U|^2=14(2M-28)-|U|^2). The pointwise inequality (k≥14s) forces (U=0) and equality for each low. In particular each high then pairs with the high sum (14P) to fourteen, giving induced degree twelve. The only possible nonempty low counts in the equality types are 7, 21 and 28.

These conclusions concern the highest orders of the minimum-cost rank-eight exceptional component; neither full spectral row is excluded.
