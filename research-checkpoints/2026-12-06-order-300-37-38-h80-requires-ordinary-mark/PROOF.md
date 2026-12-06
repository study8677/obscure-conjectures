# An ordinary marked high is necessary in the 80-high degree-37/38 row

We use the [host cap 17](../2026-12-06-order-300-37-38-h80-host-cap-17/PROOF.md), the mixed degree cap 26 and the exclusion of exceptional components in the order-300 degree-37/38 spectrum with 80 highs. The \(Q=40I-L\) Gram vectors are denoted \(q_v\); their frame operator is \(F=\sum_v q_vq_v^T\), with eigenvalues 10, 34 and 40 on their span. Let \(E_i\) be its orthogonal projector onto eigenvalue \(i\). The squared norms of the graph vectors are two on highs and three on lows. Their least-Laplacian projector Gram vectors are \(p_v=\sqrt{24}E_{34}q_v\), giving squared norms 18 on highs and 12 on lows. Let \(u=(\sum_v q_v)/40\). Then \(\langle u,q_v\rangle=1\) and \(\|u\|^2=15/2\); \(E_{40}\) projects onto \(u\).

## If all highs are attached

In the ordinary signed-root representation, an attached high at a host of weight \(D\) has even mixed degree \(40-D\), so \(D=14\) or 16. If no ordinary high roots exist, each component consists only of a host with opposite attachment pairs, so \(14a+16b=80\) forces five components of size 16. Use the five mutually orthogonal unit host coordinates \(e_s\) and eight distinct signed external coordinates in each host, with roots \(e_s\pm e_{s,i}\).

A low's host coordinate is 0, \(1/2\) or 1. At zero it meets no high of that host, at \(1/2\) it meets exactly eight (one per pair), and at 1 it meets all 16. These options, called zero, half and full, have projection squared norms 0, \(9/4\) and 1. A half low at one host is therefore zero at every other host.

Write \(N_s\) and \(t_s\) for the half and full counts at host \(s\). Every high has mixed degree 24; summing its host's incidences gives \(N_s+2t_s=48\). An opposite pair shares 14 highs and exactly the full lows and has codegree at most 22, so \(t_s\le8\). The all-high triangle count at an attached high is \(\binom{14}{2}-7=84\), and the one-low triangle lower bound is \(956-24\cdot24-2\cdot84=212\). On the other hand its \(24-t_s\) half neighbors each give seven one-low triangles, and its full neighbors each give 14. Thus \(168+7t_s\ge212\), so \(t_s\in\{7,8\}\).

## Five-dimensional center reduction

The diagonal of \(F\) on \(e_s\) is \(16+N_s/4+t_s=28+t_s/2\). For different centers its entry is \(t_{sr}\), the count of lows full at both hosts. Moreover \(\langle u,e_s\rangle=(16+N_s/2+t_s)/40=1\). From \(F=10I+24E_{34}+30E_{40}\) on the frame span, the matrix \(G=24(\langle e_s,E_{34}e_r\rangle)_{s,r}\) has diagonal \(14+t_s/2\ge17.5\) and off-diagonal \(t_{sr}-4\), with \(0\le t_{sr}\le8\). It is positive definite by strict diagonal dominance, so the \(E_{34}e_s\) span the entire rank-five space.

Every signed external coordinate \(e_{s,i}\) is orthogonal to \(u\) and \(F\)-orthogonal to every center. In its own host the two high signs cancel, and the half-low signs balance because each of the two opposite highs has exactly \(24-t_s\) half neighbors. Other hosts cannot share half lows. It follows that \(E_{34}e_{s,i}=0\), since its pairings with all \(E_{34}e_s\) vanish. Its frame norm \(2+N_s/4=14-t_s/2\) must then equal 10, proving \(t_s=8\) and \(N_s=32\) for all hosts. All 16 projector vectors from a host equal \(\sqrt{24}E_{34}e_s\), and now \(G\) has diagonal 18. The center Gram for \(E_{10}\), scaled by 120, is
\[
M=120I-16J-5G,qquad M_{ss}=14,quad M_{sr}=4-5t_{sr}.
\]
Its positive semidefiniteness gives \(|4-5t_{sr}|\le14\), so every co-count is an integer from zero to three.

## Necessary lattice point at every half-low host

For a half low \(y\) at host \(s\), let \(z_i\) be its \(P\)-pairing to the common projector vector at host \(i\). This is integral, and since those five vectors span and are independent, \(z^TG^{-1}z=12\). At every other host it is a nonedge pairing equal to codegree minus four, so \(z_i\ge-4\). At host \(s\) it is a mixed adjacent pairing for the eight signs hit, so \(z_s\le14\).

Its \(E_{10}\) projection has squared norm \(3-12/24-2/15=71/30\). The eight signed external coordinates in its own host are orthonormal in this eigenspace and consume squared norm two; the remaining \(E_{10}\)-vector occupies squared norm \(11/30\). The \(E_{10}\) center projections are orthogonal to those eight coordinates. Pairing with the remaining vector gives entries
\[
\tfrac12[i=s]-\tfrac{2}{15}-z_i/24.
\]
Cauchy–Schwarz with center norm \(14/120\) gives \(z_s\ge4\), \(z_i\le1\) for \(i\ne s\) (use their integrality and square the bounds at the excluded neighboring integers). Additionally the block Gram using the five projected centers and the remaining vector is positive semidefinite. In units scaled by 120 it is
\[
\begin{pmatrix}
M & w\\
w^T & 44
\end{pmatrix},
\qquad w_i=60[i=s]-16-5z_i.
\]
Thus each host \(s\) needs at least one such integer point.

## Exhaustive exact check

Enumerate all ten co-counts in \(\{0,1,2,3\}\). To remove relabeling duplicates, sort the weighted vertex degrees and retain the numerically least base-four encoding among permutations preserving that degree order. This keeps one representative per orbit and gives 10,688 matrices. Check all principal minors of \(M\); 1,522 matrices pass. Then for each \(s\) test \(4\le z_s\le14\), \(-4\le z_i\le1\) otherwise, and use (z^T\operatorname{adj}\(G\)z=12\det G). Only eight matrices pass at all five hosts. In each, one host has no such lattice point satisfying the larger PSD test. The standalone C++ program computes these counts using exact integer elimination and the Python script independently checks each listed failing host with rational arithmetic.

This contradicts the all-attachment assumption. Every graph in this spectrum must therefore realize at least one of the [29 remaining ordinary marked-edge modes](../2026-12-06-order-300-37-38-h80-ordinary-mark-roster/README.md); the spectrum has not yet been excluded.
