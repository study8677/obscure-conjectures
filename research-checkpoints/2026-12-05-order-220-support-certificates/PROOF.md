# Exact exclusion of the final order-220 candidate

This checkpoint concerns [§8, question 2 of Khan–Haidar](https://arxiv.org/html/2611.21670v1#S8): connected nonregular resistance-regular graphs whose Laplacian has exactly three distinct nonzero eigenvalues. It is not a bound on arbitrary resistance-regular graphs, and is not a claim about the separate monotonicity conjecture.

We start with the [published exact Gram-basis screen](../../2026-12-05-order-220-rank-four-bases/PROOF.md) for the only remaining spectrum at order 220, with positive eigenvalues 5, 24, 33 and vertex degrees 30, 31. The screen yields 21,516 Gram bases in five streams. We test supports of the projected degree/code types for each basis, allowing any nonnegative population in the tests below. Exclusion of a basis does not require solving an integer program.

## Necessary equations

Let `w` be the column of four basis products in the scaled projector Gram and `z=(w-2)/5` coordinatewise. For total population, the target consists of the two degree-class sizes, the four sums (all −88), and the ten second moments `(2660 G_ij+880)/25`. Subtract the contribution of the four mandatory basis vertices and call the remaining integer target `b`. Each extra vertex of its type contributes a known column of `A`. Its population is nonnegative, giving `A x=b`.

If two distinct types coexist, at least one choice of adjacency must give a nonnegative integral codegree, within its ordinary degree upper bound, and satisfy the Cauchy–Schwarz inequalities for all three spectral projectors. These are necessary inequalities for both classes. The verifier recomputes compatibility from the basis Gram and the type products. It does not treat any compatible pair as guaranteed to occur.

The optional marked-neighbor system adds counts of neighbors by type at each of the four basis vertices. For a mark of degree `d`, their total is `d`, and their sum in the shifted coordinates is `(d−5)z_mark−2` coordinatewise. This is the eigenvector equation for the projector of the eigenvalue 5, with the constant shift applied. A type that cannot occur along an edge contributes no neighbor variable. If adjacency is forced, its neighbor count equals total type population minus the mark when it is of that type. If either adjacency is possible, its neighbor count is bounded above by that same quantity. A nonnegative slack turns each such upper bound into an equality.

## Exact checker

A leaf is an integer separating form `y` with `y·b<0` and `y·A_j≥0` for every allowed column. Taking the dot product of a hypothetical nonnegative solution with that form gives a contradiction. An internal node gives pairwise incompatible types. At most one member of that set occurs, so the children, each keeping one and forbidding the others, cover every possible support, including one using none of them.

The generator can use a floating-point LP solver to suggest a split or an integer witness. Numerical infeasibility alone never excludes a case. The Python verifier reconstructs the integer matrices, tests the signs exactly, and validates every branch back to the full support. An omitted basis ID is unresolved by this checkpoint. The certificate ledgers and replay summary give the exact amount of progress.

If all five ledgers replay with no omitted basis, then the only remaining positive-eigenvalue spectrum at order 220 is impossible. The checkpoint is finite-order evidence and makes no claim about existence in unbounded order. The earlier [221–223 checks](../../2026-12-05-orders-221-225-screens/PROOF.md) are separate exclusions.
