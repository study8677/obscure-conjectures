# A sign-energy bound for the remaining opposite-pair hosts

Let \(J,p,k,s\) have their previous meanings: \(J\) highs at the host, \(p\) opposite pairs, mixed degree \(k=30-J\) of each paired high, and \(s\) integral lows adjacent to both roots of any pair. The value \(s\) is independent of the pair: an integral low with host coordinate one hits both roots of every pair, while any other integral low hits neither root of any pair. Each half-integral low hits one root of each pair. Thus their common population is \(B=2(k-s)\ge28\). Consider only the [five unresolved modes after excluding weight 16](../2026-12-06-order-315-27-28-a5-host16-excluded/PROOF.md).

Write \(S\) for the \(B\times p\) matrix of signs on the paired axes; every column is balanced. Two highs on distinct paired axes are adjacent and already have \(J-4\) common high neighbors. The codegree cap 19 leaves \(23-J-s\) half-lows per quadrant of their two sign columns. By balance, opposite quadrants have equal population and the other two have the same population, summing to \(B/2\) along either row or column. The absolute correlation is consequently at most \(2(2(23-J-s)-B/2)=B-28\).

Let \(T\) be the \(Q\) frame operator and \(g_i\) the projection of paired unit axis \(u_i\) onto its eigenspace of eigenvalue 25. The axis lies in the \(Q\) span and is orthogonal to the 30-eigenvector (the center), so \(Tu_i=9u_i+16g_i\). Its \(T\)-diagonal is \(2+B/4\), giving \(\|g_i\|^2=(B-28)/64\). Define \(r_i(v)=\langle q_v,g_i\rangle\) on vertices. Evaluating the Laplacian relation at each half-low as in the weight-16 proof yields
\[
 A S_i=4S_i+32r_i|_{\rm half}
\]
for the half-low induced adjacency \(A\). Also \(\langle u_i,Tg_i\rangle=25\|g_i\|^2\); the two original highs contribute \(2\|g_i\|^2\) to that pairing, and only half-lows contribute otherwise. It follows that \(S_i^{\mathsf T}r_i|_{\rm half}=46\|g_i\|^2\). Consequently
\[
 \operatorname{tr}(S^{\mathsf T}AS)=p(27B-644).
\]

For two distinct sign rows let \(z\) be their dot and \(e\) their adjacency indicator. Since \(z\equiv p\pmod2\), the elementary square bound
\[
 e z\le (z^2+4z+c)/8,\qquad
 c=3\text{ for odd }p,\quad c=4\text{ for even }p
\]
holds: for each sign of \(z\) it is the bound for \(\max(z,0)\), checked at the nearest integer values and then by the quadratic. For even \(p\) the alternative \(e z\le z^2/4+z/2\) also holds. The sums over ordered distinct pairs of \(z\) and \(z^2\) are \(-Bp\) and \(\operatorname{tr}((S^{\mathsf T}S)^2)-Bp^2\). By the correlation bound, the latter is at most \(pB^2+p(p-1)(B-28)^2-Bp^2\).

For \(p=4\), the even alternative loses at least two on each pair of rows in the same antipodal paired-pattern class, as \(|z|=4\) on that pair. There are at most eight such classes; distributing \(B\) memberships as evenly as possible minimizes the number of ordered within-class pairs. This correction applies even when some full projections are repeated. Apply it to the even alternative before taking the tighter bound.

The replay checks these integer/rational inequalities and compares the upper bounds with the required trace. The \((14,7)\) mode cannot occur for any \(s\). In the other four modes only \(B=28\) remains. This is not an exclusion of the full spectral row.
