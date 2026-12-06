# Excluding a rank-65 high-root span

Use the [abstract-component roster and integer-gauge moment sets](../2026-12-06-order-300-37-38-h80-span-65/PROOF.md). The Gram vectors for \(Q=40I-L\) span 67 dimensions. Let \(u=\sum_v q_v/40\), let \(u_R\) denote its component orthogonal to the high-root span, and write \(U=\|u_R\|^2>0\). A low's projection \(q_y^H\) onto the high span is described for this check by \(a_y=\|q_y^H\|^2\) and \(b_y=q_y^H\cdot u\). The possible pairs \((a_y,b_y)\) are computed by the same component moment sets as in the linked proof; they form a superset, so excluding all choices excludes the row.

## A common rational square class

If the high-root rank is 65, its complement in the full Gram space is two-dimensional. Project \(q_y-q_y^H\) onto \(u_R\) and its perpendicular line in that complement. Its signed coefficient on the perpendicular unit vector has square
\[
\tau_y=3-a_y-\frac{(1-b_y)^2}{U}.
\]
All these values are rational and nonnegative. More precisely, the inner product of any two low projections \(q_y^H,q_{y'}^H\) is rational: on each ordinary component the true projection subtracts a rational gauge mean from an integral representative, and on each isolated attached component the coordinates are integral or half-integral. The squared norm \(U\) and all parallel coefficients' pairwise products are rational as well. Since the full low Gram entries are integers, the product of any two signed perpendicular coefficients is rational. Thus if \(\tau_y,\tau_{y'}>0\), their product is a rational square. Equivalently all positive \(\tau_y\) have one common square class, represented in the script by the squarefree part of numerator times denominator. At least one \(\tau_y\) is positive, since the full span includes the perpendicular line and all highs have zero coefficient there. Values \(\tau_y=0\) can occur in any class.

## Exact necessary tests for a single class

Sum the top residual pairings over the 220 lows. Because \(\sum q_v=40u\) and the highs have no residual, we obtain
\[
\sum_y b_y=220-40U.
\]
A candidate class must support this sum with exactly 220 terms, so the mean must lie in its range, the scaled target must be integral, and the differences of the scaled possible \(b\)'s give the congruence checked in the script. For every isolated attached host, some low must use a half coordinate there. Indeed its opposite attached roots have mixed degree \(40-D\) and share all the full-coordinate lows, of which at most \(22-(D-2)=24-D\) are allowed by the nonedge codegree cap. The replay therefore requires a possible low of the same square class (or zero \(\tau\)) with the half-coordinate component pair \(((D/2+1)/4,1/2)\) at this host.

Finally let \(\alpha_y=(1-b_y)^2/U\) be the squared coefficient along the residual top direction. The frame spectrum is 10, 34, 40. For the unit perpendicular direction, orthogonal to \(u\), its frame sum is between 10 and 34. For the unit residual top direction, the squared top projection is \(U/(15/2)\), giving the bounds
\[
10\le\sum_y\tau_y\le34,\qquad
10+4U\le\sum_y\alpha_y\le34+\frac45U .
\]
No high contributes to either sum. We first discard a class if even 220 times its largest \(\tau\) is too small. Otherwise relax multiplicities of the possible moment pairs to nonnegative reals, use the count and top-pairing equalities, and impose these four frame inequalities.

This is a bounded polytope since all multiplicities are nonnegative and sum to 220. If it is nonempty, it has a vertex; at that vertex the independent equalities plus a subset of active inequality rows determine the coordinates uniquely. The replay checks all such systems by exact rational elimination. In all seven rank-65 abstract rows, every square class either fails an earlier necessary test or has an empty frame polytope. The resulting component roster has 226 rows and maximum high-root rank 64. The spectrum is not excluded by this checkpoint.
