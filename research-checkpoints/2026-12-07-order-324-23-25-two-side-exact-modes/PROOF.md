# Exact two-site-side signless inertia

For the [largest ordinary bipartite host](../2026-12-07-order-324-23-25-largest-host-screen/PROOF.md) in the order-324 degree-23/25 row, suppose the smaller side has two sites and the other side \(b\) sites. Every opposite site has degree one or two, by connectivity. Let \(n_1,n_2,c\) count those adjacent only to site one, only to site two, and to both. Then \(c=N-b\ge1\) and the two small-side degrees are \(n_1+c,n_2+c\). For a given \((b,N)\), the only freedom up to isomorphism is the choice of the two degrees summing to \(N\); the code exhausts them with both at least \(c\) and at most \(\min(23,b)\). The order 23 cap is a relaxation of the earlier frame-derived site cap.

The high-block nonzero eigenvalues agree with those of \(Q_B\), the signless Laplacian of the ordinary base, by the unsigned incidence matrix. The budget \(p\) in each tuple is its **actual** number of eigenvalues above nine. In \(Q_B-9I\), the \(b\) opposite-side coordinates have diagonal \(-8\) (degree one) or \(-7\) (degree two), with no off-diagonal entries among them. Eliminating this negative diagonal block by congruence leaves exactly the positive index of
\[
\begin{pmatrix}
n_1+c-9+n_1/8+c/7 & c/7\\
c/7 & n_2+c-9+n_2/8+c/7
\end{pmatrix}.
\]
Each degree-one neighbor contributes the indicated diagonal \(1/8\), and each common degree-two neighbor contributes \(1/7\) to both diagonal and off-diagonal entries. A negative determinant gives exactly one positive mode. For positive determinant the trace sign distinguishes two from zero; for zero determinant the trace distinguishes one from zero. All tests are rational. A tuple fails if no compatible degree pair produces exactly its prescribed \(p\).

The verifier applies this to the earlier 9,869 two-side tuples and rejects 5,499. For the 4,370 survivors, 1,097 have one positive mode and 3,273 have two. No other side size is changed by this checkpoint.
