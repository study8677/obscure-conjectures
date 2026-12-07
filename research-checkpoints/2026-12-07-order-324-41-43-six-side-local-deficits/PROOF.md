# A sharper one-neighborhood Schur test using actual missing incidences

Use the 921 profiles from the [union-contrast screen](../2026-12-07-order-324-41-43-six-side-union-contrast/PROOF.md). We check 57 specified members, all at level ten, equal even base parity, both safety thresholds three, and mode cap five. After excluding degree sequences with too many hubs (degree at least ten), each enumerated sequence for those members has exactly five hubs and one remaining Y site \(y\), of degree \(d\le8\). This is checked explicitly. Each Y degree is at most 35: a larger degree would be guaranteed safe and exceed its weighted degree 35.

The [hub-inertia condition](../2026-12-07-order-324-41-43-six-side-hub-inertia/PROOF.md) requires the Schur complement of the five positive hub diagonals in \(Q_B-9I\) to be negative semidefinite. Write \(H_j\) for hub degrees, \(U=N(y)\) for the set of \(d\) X sites adjacent to \(y\), and \(x_j\) for the number of hub \(j\)'s neighbors in \(U\). Their individual intervals are
\[
\max(0,d+H_j-s)\le x_j\le\min(d,H_j).
\]
Let \(A=\sum_{i\in U}(9-\deg i)\), \(T=9s-N\), and \(\Delta=5s-\sum_jH_j\). Test the X vector one on \(U\), \(z\) on its complement, and choose the sole nonhub's coefficient to maximize the form. This contributes the positive term \(d^2/(9-d)\). The X and eliminated hub penalty is exactly
\[
(1-z^2)A+z^2T+
\sum_j\frac{(x_j+z(H_j-x_j))^2}{H_j-9}.
\]

For \(-1\le z\le1\), bound \(A\) in three ways. First, counting degrees incident to \(U\) gives \(A=3d+\sum_j(d-x_j)\). Second, parity rounding gives \(A\le3d+2\sum_j(d-x_j)\): an X neighbor of \(y\) would have degree six without hub misses and loses at most two per missed incidence. Third, replacing the sums of misses by their host-wide caps and noting \(\deg i\le4\) on \(X\setminus U\) (even degree with at most five hub neighbors) gives
\[
A\le\min(3d+\Delta,\ 3d+2\min(\Delta,5d),\ T-5(s-d)).
\]
For each affine bound, combine its separate \(x_j\) term with the corresponding hub quadratic. This is a convex scalar function of \(x_j\), so its maximum on its interval is attained at an endpoint. Summing these separate maxima is a valid upper bound without making any claim regarding compatibility of the maximizing endpoints. The constant bound likewise uses endpoint maxima. Take the minimum of the three valid resulting upper bounds on the penalty.

If the penalty bound is less than \(d^2/(9-d)\), the Schur complement has a positive direction, beyond the exhausted mode budget. The exact replay uses \(z=j/32\) for \(-32\le j\le32\). It verifies all 57 profile keys are in the earlier 921 and checks every parity-admissible degree sequence for each of them. The earlier elementary cuts remove 6,484 sequences, and the tightened test removes all 666 others. The smallest positive margin of the first successful witnesses in the grid is \(687/454784\). Thus there are 57 profile exclusions beyond the preceding checkpoint.
