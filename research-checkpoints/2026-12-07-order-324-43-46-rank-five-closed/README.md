# Order 324, degree 43/46: the rank-five spectral row is excluded

The dominant high component has rank at least 31. A low vertex's projection into that component has squared norm at most 5, which forces its signed-incidence coordinates to be integers. Petals would then give a forbidden Laplacian eigenvalue. In the remaining ordinary line graph, regularity on the high vertices requires at least 140 total units from the low projections, whose norm budget supplies at most 110.

See the [analytic proof](PROOF.md), including a reusable integral-coordinate obstruction. Run `bash replay.sh` with Lean 4.36.0 and Python 3. Lean checks the integer implications, and Python checks the rank and degree budgets and independently tests the signed-incidence and alternating equations on small bases. The generalized line graph classification is a cited mathematical input, not formalized here. This excludes only the stated spectral row.
