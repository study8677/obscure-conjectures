# A maximum-determinant basis containing at least three highs

Work at order 324, degrees 31/33, roots 2,27,36, multiplicities 4,116,203 and 202 high vertices. The Gram \(P=(L-27I)(L-36I)-3J\) is centered and rank four. Its frame operator is \(850I\) and its diagonals are 8 and 12. For the high part of the frame, the operator trace is \(202\cdot12=2424>2\cdot850\); at least three high vectors are independent.

Choose a maximum-determinant basis with at least three highs. Use the [restricted basis proof](../2026-12-06-order-324-rank-four-modular-bases/PROOF.md) with high and low exchanged. In particular the determinant threshold is
\[
\Delta\ge\frac{850^3(2424-2\cdot850)}{2(\binom{202}{4}+122\binom{202}{3})}.
\]
The determinant square-class and directed replacement tests also remain the same. The exterior degree counts are 122 and 202. Every regenerated basis is first tested over the same small prime fields and prime-power rings, then by the exact [directional moment bounds](../2026-12-06-order-324-31-34-32-33-rank-four-closed/PROOF.md).

For the 3,002 remaining bases the replay checks all population boxes with the same full frame sums. In 2,813 instances a full-frame certificate suffices. For the other 189, mark one actual anchor of the basis, impose its neighbor counts, forced and forbidden edges, and the four coordinate equations from \(LP=2P\). Each signed/nonnegative multiplier tuple is checked against the exact equations and box. The hash merely fixes the order of the regenerated basis list used to index these witnesses. All bases are covered, giving the claimed specific spectral exclusion.
