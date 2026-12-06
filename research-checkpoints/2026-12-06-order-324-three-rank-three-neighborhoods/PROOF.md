# One-anchor neighborhood refinements for rank three

Use the exact [rank-three Gram and lattice screen](../2026-12-06-order-324-two-rank-three-spectra/PROOF.md), with the same maximum-determinant basis, canonical presentation, and integer type equations. This replay extends the check on a basis by allowing a marked anchor and checking its integer-coefficient neighborhood equations.

Let \(x_t\) be the population of a Gram type \(t\), with degree class \(j_t\) and three anchor products \(v_t\). Pick one of the three actual anchors \(w\), with degree \(d\), population type \(t_w\) and product vector \(v_w\). Let \(y_t\) count neighbors of \(w\) in type \(t\), excluding \(w\) itself. Then
\[
0\le y_t\le x_t-\mathbf 1_{t=t_w},\quad
\sum_t y_t=d,\quad
\sum_t y_t v_t=(d-a)v_w.
\]
The last vector equation follows from \(LW=aW\) for the least-root Gram \(W\). In computing the edges to \(w\), its pairing with type \(t\) is the associated entry of \(v_t\), so the exact codegree interval gives the allowable edge bits exactly as before. If a nonedge is impossible, \(y_t=x_t-\mathbf 1_{t=t_w}\); if an edge is impossible, \(y_t=0\). The total high-neighbor count is constrained between the least and greatest counts satisfying the original cubic triangle test at \(w\). Every model count is an integer necessity, but a contradiction over its real population box already rules it out.

For each basis the replay either checks a preceding signed box witness, a full or support-restricted lattice contradiction, or one-anchor neighborhood multipliers. In the last case equality multipliers are signed and upper-bound multipliers nonnegative. Minimizing the exact combined coefficients over the variable box must give more than the right side. The allowed choice of anchor can vary from basis to basis, since all three anchors are actual vertices in any realization.

For degree 23/25 with roots \(4,18,27\) and rank three, 136 bases fail the box and 13 fail the neighborhood check. For 43/46 with roots \(6,36,48\) and rank three, the counts are 621 box, 10 lattice/support, and 28 neighborhood. For 47/52 with roots \(4,42,54\) and rank three, they are 671 box, five lattice/support, and 35 neighborhood. These exact exclusions refer to the specific spectral rows listed in the ledger, not to all rows with those degree pairs.
