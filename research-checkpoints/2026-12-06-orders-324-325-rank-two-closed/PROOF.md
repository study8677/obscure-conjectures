# Completing the rank-two cases

Use the [first rank screens](../2026-12-06-orders-324-325-first-screens/PROOF.md) and the [three additional order-324 exclusions](../2026-12-06-order-324-one-vertex-moments/PROOF.md). For each remaining rank-two spectrum, the earlier frame test chooses a pair of independent anchors \(v,w\), enumerates their pairings, and gives the finite list of possible degree-and-product types. Here we reuse the earlier multiplier for any anchor pairing already refuted. For other pairings we try every possible edge bit \(\epsilon\) between the anchors, determined by its common-neighbor interval, and enforce their joint neighborhood constraints.

For type \(t\), let \(x_t\) be its population including the anchors; \(f_t\in\{0,1\}\) counts the anchor of that type, if any. The anchors have different types because they are independent. Let \(y_{v,t},y_{w,t}\) count neighbors of each anchor among the \(x_t-f_t\) other vertices, and let \(z_t\) count the common neighbors. Impose
\[
0\le y_{v,t},y_{w,t}\le x_t-f_t,\quad
0\le z_t\le\min(y_{v,t},y_{w,t}),\quad
z_t\ge y_{v,t}+y_{w,t}-(x_t-f_t).
\]
For either anchor, if the type pairing admits only an edge in the exact codegree interval, all the vertices of that type other than the anchors must be its neighbors; if it admits no edge, none is a neighbor. The model enforces both conditions separately.

The total neighbors of each anchor outside the other anchor equal its degree minus \(\epsilon\). In each anchor-product coordinate \(j\), the neighbor sum over all neighbors is \((d-a)\) times the marked anchor's product in coordinate \(j\), by \(LG=aG\). Subtract the opposite anchor contribution \(\epsilon\) times its coordinate to obtain the sum over these other neighbors. Their common-neighbor total is the exact codegree from the anchor edge bit and Gram product. The model also uses the smallest and largest admissible count of high neighbors of each anchor: to obtain this interval, run the customary triangle test from the cubic identity and keep counts making the doubled triangle count nonnegative, even, and at most \(d(d-1)\). Remove the opposite anchor if it contributes. These are necessary bounds only.

The checker uses exact population boxes and integer signed multipliers on equalities, nonnegative ones on upper bounds. As in the first check, taking the minimum combined left side over the box gives a lower bound, which is strictly larger than the combined right side for each certified contradiction. Equations and inequalities can be divided by their common positive integer content before checking a certificate.

The sole edge state left by those rational-box arguments is at 324, degrees 85/88, with scaled anchor product \(-5832\) and nonadjacent anchors. Among its four high types, the first anchor products divided by 5832 are \(-1,-1,1,2\). The scaled high square moment is 520, while the high population is 260. Subtracting the latter from the former forces three times the population of the last type to be 260, impossible for an integer population. The checker verifies the same contradiction by divisibility directly on the unscaled equations.

This completes all six indicated rank-two spectra. The remaining counts at 324 and 325 are 35 and four; this checkpoint does not rule out either order.
