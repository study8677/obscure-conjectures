# E7 excluded in both the 37/38 and 45/46 least-root-four order-320 rows

The [center reduction](../2026-12-06-order-320-two-a4-e7-minuscule-centers/PROOF.md) leaves only the minimal E7 center \(z\) of squared norm \(3/2\). The high vectors belong to its 27-root slice, and the possible sizes are \(18,19,20,21,22,23,24,27\). The same exact high subset search is replayed here. Only the distribution of lows is new.

## Low projection capacity and common neighbors

The projection \(y\) of any low into the E7 span has integral products against the generating roots, hence is an E7 dual vector of norm square at most three. A bounded dominant-direction enumeration and its full Weyl closure give exactly 183 vectors: the zero vector, 56 of square \(3/2\) and 126 of square two. The script checks the enumeration using the positive inverse Cartan entries and Weyl reflections. To be admissible for a selected high subset, each of its products with the selected roots must be zero or one, because the full \(Q\)-pairing of a high and a low is their adjacency indicator. The 1-products give the high mask of that projected low type. The zero type never contributes to a high's degree.

If a nonzero projection \(y\) of square \(q\) occurs for \(b\) lows, their residual vectors \(r_v\) orthogonal to E7 each have square \(3-q\). As the full low-low pairings are at most one, each residual dot is at most \(1-q\). Consequently
\[
0\le\left\|\sum_v r_v\right\|^2\le b(3-q)+b(b-1)(1-q)=b(2-b(q-1)).
\]
Thus each type of square \(3/2\) has capacity four and each type of square two has capacity two. **At saturation its residual vectors sum to zero.**

For every high \(i\) of the selected subset, let \(k_i=d_H-\deg_H(i)\) be its mixed degree, \(C_i\) the sum of capacities of admissible types hitting it, and \(C_{ij}\) that sum for types hitting both \(i,j\). Necessarily \(k_i\le C_i\). The number of actual lows hitting \(i\) and not \(j\) is at most \(C_i-C_{ij}\), so at least \(k_i-C_i+C_{ij}\) hit both. Combine this lower bound with the symmetric one and the actual number of common highs, and compare to the high-pair cap. The high edge/nonedge caps are 30/26 for degree 38 and 38/34 for degree 46, from the respective projector formulas.

## Exhaustion and saturation contradiction

For degree 46 no selected high subset survives the individual degree bounds. For degree 38 no size above 18 survives, and the individual and pair tests leave 7920 size-18 subsets. In all of those subsets, a final elementary contradiction is found without a linear or floating-point solver. For a high with \(C_i=k_i\), every admissible type hitting it has to occur at full capacity, since no other type can supply its neighbors. Mark all types forced by these equalities. If two marked types \(y,z\) have negative projected dot, their full cross pairing sum is their multiplicity product times \(\langle y,z\rangle\), since both residual sums are zero. But it is a sum of zero-or-one full pairings between distinct groups of lows and cannot be negative. The exact replay finds such a pair in every one of the 7920 survivors.

Thus E7 is impossible in both rows. Together with the earlier component reductions they could now only have high components that are attachment-free bipartite simple line bases. Neither full spectrum is excluded by this packet.
