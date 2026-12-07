# The three-mark branch of the smaller-side-five host is impossible

Use the [five-side gauge screen](../2026-12-07-order-324-42-43-side-five-gauge-screen/PROOF.md). If a three-mark low occurs, the host sizes and edge count must be (s,N)=(23,115),(25,121),(25,123),(25,125). Its enlarged gauge space W has dimension s+5. All outside highs are individually orthogonal to W. Let \(P'\) be the orthogonal projection of the common vector \(P\) to \(W^\perp\), of squared norm \(D=36/5-(s+20)/9\). Its inner product with each outside high is one.

The compression \(F_\perp\) of the frame operator to \(W^\perp\) has dimension \(n=49-(s+5)\), eigenvalues at least 13, and trace \(634-15s-2M\), where \(M\) is the number of negative marks. Its largest eigenvalue is at most \(634-15s-13(n-1)\), since the other \(n-1\) eigenvalues contribute at least 13 each. Consequently
\[
188-N\ \le\ \sum_i|\langle P',g_i\rangle|^2
=\langle P',F_\perp P'\rangle
\ \le\ D(634-15s-13(n-1)).
\]
The left inequality uses only the outside highs; ignoring the other squares cannot increase the sum. The upper bound is \(3161/45<73\) for \(s=23\) and \(55<63\le188-N\) for \(s=25\). All four possibilities contradict the inequality. Therefore every low has at most two marks, with the six cases from the previous checkpoint still subject to analysis.
