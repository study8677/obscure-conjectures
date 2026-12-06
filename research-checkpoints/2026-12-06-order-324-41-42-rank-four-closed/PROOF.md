# Exact rank-four exclusion for degree 41/42

Work at order 324, degrees 41 and 42, roots 3,36,45, multiplicities 4,107,212, and 120 high vertices. The centered least-root Gram \(P=(L-36I)(L-45I)-5J\) has diagonals 16 and 19 and frame operator \(1386I\) on its rank-four space. The low contribution has trace \(204\cdot16=3264>2\cdot1386\), so at least three low vectors are independent.

Choose a maximum-determinant basis with at least three lows. The [restricted basis argument](../2026-12-06-order-324-rank-four-modular-bases/PROOF.md) bounds its determinant below by
\[
\frac{1386^3(3264-2\cdot1386)}
 {2(\binom{204}{4}+120\binom{204}{3})}
\]
and gives the same determinant square-class and coordinate-replacement tests. The replay enumerates all surviving candidates at the allowed codegree lower bounds and exact projection equations. Small prime and prime-power lattice tests followed by the [directional moment bounds](../2026-12-06-order-324-31-34-32-33-rank-four-closed/PROOF.md) leave 797 bases.

For each of these, the Python verifier checks the exact degree population, centered frame moments and allowed type box. In 792 cases the full-frame equations themselves suffice. The last five use a selected actual anchor's forced and forbidden edges, total degree and the four projected neighbor-sum coordinates from \(LP=3P\). Every proof multiplier is checked as an integer; the verifier uses no optimizer. The hash indexes the deterministic freshly regenerated basis list; it does not replace either the screening or the certificate checks.
