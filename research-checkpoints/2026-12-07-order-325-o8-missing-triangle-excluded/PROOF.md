# Excluding the rank-eight ordinary base \(K_8\) minus a triangle

Use the [25-root minimum E8 orbit](../2026-12-07-order-325-minimum-e8-order25-trace/PROOF.md) and [order-325 parity and triangle identities](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md). The exact root replay of that unique admissible orbit can be extended as follows. Among the basis-bit projections, keep those of squared norm one and dot \(1/2\) with the common projection \(P_U\). There are eight, pairwise orthogonal. Evaluating the chosen roots in their orthonormal basis gives a one on exactly two coordinates for each root, with the three missing pairs forming a triangle. Thus this minimum-cost E8 configuration is ordinary, and may be represented by the base \(K_8\) minus a triangle. Conversely that is the only possible all-odd ordinary base with eight sites and 25 edges: the complement is even with three edges. The all-even case has degrees at most six and order at most 24.

Write \(U\) for the five universal sites and \(T\) for the three sites of the missing triangle, with ordinary degrees seven and five respectively. The common projection in the ordinary coordinates is \(P_0=(1/2,\ldots,1/2)\); write \(P'\) for the remaining part of \(P\). The low projections are:
- \(A_i=e_i\), one positive integer mark, squared norm one;
- \(D_J=\sum_{i\in J}e_i\) for a pair \(J\subset T\), two positive integer marks, squared norm two;
- \(B_i=P_0-e_i\) (half-integral with one negative), \(E_J=P_0-\sum_{i\in J}e_i\) (two negatives \(J\subset T\)), \(F=P_0-\sum_{i\in T}e_i\) (three negatives), or \(C=P_0\) (no negative); all have squared norm two;
- the zero projection.

This list follows from the ordinary nonbipartite integrality dichotomy: integral marks are nonnegative since every site has degree at least five; three unit marks use all the norm with noninteger \(P\) dot, and two positive marks can only use a missing pair. A strictly half projection must have eight coordinates of magnitude \(1/2\), with independent negative set. Use the same letters for lows of the listed types when no ambiguity arises. The residual dots with \(P'\) for \(A,D,B,E,F,C\) are respectively \(1/2,0,-1/2,0,1/2,-1\). Their residual squared norms are one except for A (two). Each B label, F, and C is unique: equal projection of squared norm two forces opposite unit residuals, which cannot have equal nonzero \(P'\) dot. Distinct B residues are orthogonal, and the Bs are adjacent, because their projected dot is one and their equal charges forbid opposite residuals. Each D or E support occurs at most twice by the opposite-unit-residual condition.

## No C; counts for other types

If C exists, it is adjacent to every B with residual dot \(-1/2\) against each of their orthogonal unit residuals (projected dot \(3/2\)). There are at most two Bs in this situation. Indeed more than four exceeds its squared residual norm one, four forces its \(P'\) dot to be \(+1\), and three would leave squared norm \(1/4\) and require dot \(-7/4\) with the remainder of \(P'\). This is impossible since the latter squared norm is at most \(65/7-2-3/4\), so their squared dot is at most a quarter of that, below \(49/16\).

A C low sees 25 component highs, giving 135 high-high triangles, and by even high-neighbor parity it sees at least one outside high. Among the other \(R=L-25\) neighbors, at most \(R-1\) are lows. A B contributes at most 20 common block highs, and other lows at most 15 (C is unique). Outside highs give zero mixed triangles with the block. Thus \(135+40+15(R-3)+\binom R2\) bounds triangles, giving 256 or 350, below the required 257 or 355 at \(L=32,36\), respectively. Hence no C exists.

Let \(b,e,f\) count Bs, Es, Fs, with \(b\le8,f\le1\). Use \(A_i,B_i,D_i,E_i\) for the counts at a label or of pairs containing that label. (A B label count is zero or one.) For high \(uv\) with \(u,v\in U\) the low-neighbor count is \(N=H-12\), where the full high degree is \(H=L+1\). The projected low counts give
\[
(A_u-B_u)+(A_v-B_v)+b+e+f=N.
\]
Thus all \(A_u-B_u\) for \(u\in U\) equal a constant \(t=(N-b-e-f)/2\). On \(uv\) with \(u\in U,v\in T\) the high has induced degree ten; the respective low count equation gives
\[
A_v=t+2+f+B_v-D_v+E_v.
\]
Even allowing two per E support gives \(e\le6\), and \(N\ge21\), so \(t\ge3\); since \(D_v\le4\), we have \(A_v\ge1\). An E duplicate would force opposite residuals, but an A at one of its negative sites (now known to exist) must have residual dot \(+1/2\) with either E residual, since the projected dot is \(-1/2\) and the residual norm product is less than \(3/2\). Thus E is unique per pair and \(e\le3\).

A D residual is orthogonal to every B residual: their projected dot is integer, so the residual dot is \(0,\pm1\). Either unit equality would give inconsistent \(P'\) charge. An E residual must have dot \(\pm1/2\) with every B, since projected dots are \(1/2\) or \(3/2\); hence no E can occur when \(b\ge5\). Finally F is nonadjacent to every B with label outside \(T\), since their projected dot is zero and residual dot one would force equal residuals of opposite charge.

## In degree 36/37, at most four B lows

Suppose \(b\ge5\) and \(B_w\) occurs at \(w\in T\). There are 20 high neighbors within the block and 95 triangles through pairs of those highs (the neighbor base is \(K_7\) minus one edge). Among the remaining 16 neighbors, count mixed triangles with block highs minus forced missing edges among those 16. The other \(b-1\) Bs all occur there; if \(r\) is the number with labels in \(T\) including \(w\), they give \(14(b-1)+(r-1)\) mixed triangles. D neighbors can only use the pair of \(T\) not containing \(w\), so there are at most two, each giving ten mixed triangles and missing at least \(r-1\) Bs among these 16. The F (if adjacent) contributes ten and misses the \(b-r\) Bs at labels outside \(T\).

An A residual has dot \(\pm1/2\) with every B residual (for its own index the sign must be positive, yielding nonadjacency). Write \(p\) for its number of plus signs. Its remaining norm squared after these orthonormal B directions is \(2-b/4\), and its dot with the remainder of \(P'\) is \((2+2p-b)/4\). Cauchy–Schwarz bounds this squared by \((2-b/4)(19/3-b/4)\) in degree 36/37. Thus for \(b=5,6,7,8\) the respective upper bounds on \(p\) are \(5,5,4,3\) (the last follows from the zero remaining norm). An A among the 16 neighbors supplies at most six mixed triangles and misses at least \(b-p\) other Bs (it already touches \(w\)). Its adjusted contribution is at most \(6-b+p\). There are no Es. Padding with the maximum of two Ds and one F increases the upper bound, since their adjusted contribution bounds \(11-r\) and \(10-b+r\) are at least \(6-b+p\). Fill all remaining places by the A upper bound, which is nonnegative. Thus the triangle count is at most
\[
95+\binom{16}{2}+14(b-1)+(r-1)+2(11-r)+(10-b+r)+(14-b)(6-b+p).
\]
For \(b=5,6,7,8\) this is at most 351, 350, 344, 342 respectively, below \((684+20)/2=352\).

It remains to rule out \(b=5\) with no B in \(T\), since \(b>5\) forces one there. For \(w=B_u,u\in U\) we have 18 internal high neighbors and 78 triangles through pairs of them (the positive base is \(K_7\) minus the triangle). Among the other 18 neighbors, the four Bs contribute \(4\cdot12=48\) mixed triangles. F is nonadjacent to \(w\). A D supplies at most eight mixed triangles. An A in \(U\) supplies at most six and misses at least one other B (its own label); it also misses every D because its residual off the five B axes has squared norm \(3/4\), it dots orthogonally to the D projection in the block, and the D residual is unit and orthogonal to those axes. An A in \(T\) supplies at most four and misses every D not containing its label, by the same norm bound.

Let \(d\) be the number of D neighbors. If \(d=0\), allow 14 As each adjusted at most five, and get at most \(78+153+48+70=349<351\). For \(1\le d\le3\), each adjusted A is at most four, yielding \(78+153+48+8d+4(14-d)\le347\). For \(5\le d\le6\), at most four Ds use any given label, so each A is at most \(4-(d-4)\); the resulting bound is below 351. For \(d=4\) the arithmetic upper bound is exactly 351, requiring all ten A neighbors to be at a label of \(T\) which belongs to all four Ds (otherwise the adjusted bound drops). At most one such label exists because each D support has at most two copies. All Ds are neighbors of \(B_u\), so their total count is four. At that label \(t=(25-5)/2=10\) and \(A_v=t+2-D_v=8\), fewer than ten. Thus equality is impossible, and \(b\le4\) holds in degree 36/37.

## Final triangle envelope at a high with two universal endpoints

Choose high \(g=ij\) with \(i,j\in U\). It has 12 high neighbors, with 36 triangles through pairs of them (two incident cliques of size six and six extra wedges through common base neighbors). Its \(N=H-12\) low neighbors include the two A groups of sizes \(d_1=t+B_i,d_2=t+B_j\), and \(o=N-d_1-d_2\) others. Each A contributes six mixed triangles, each of the \(b-B_i-B_j\) Bs contributes ten, each E eight, and F six. The mixed total is therefore \(6N+4(b-B_i-B_j)+2e\).

Two lows of the same A group share at least seven highs. Under the [low common-neighbor bound](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md), within \(g\)'s low neighborhood a pair in that group has at most \(K-7+3\epsilon\) shared neighbors, where \(K=14,18\) respectively and \(\epsilon\) is its adjacency bit. If \(E_i\) counts edges within group \(i\), \(X\) counts edges between the groups, and \(Y_i\) counts edges from group \(i\) into the \(o\) other lows, the [minimum-wedge function](../2026-12-07-order-325-odd-hubs-cap15/PROOF.md) yields, for each group \(i\) and the other group \(j\),
\[
W(d_i,2E_i)+W(d_j,X)+W(o,Y_i)\le(K-7)\binom{d_i}{2}+3E_i.
\]
The script maximizes the remaining triangle contribution \(E_1+E_2+X+Y_1+Y_2+\binom o2\) over these necessary inequalities. For each \(X,E_i\) it finds the largest allowed \(Y_i\) by monotone integer search. It checks every allowed \(b,e,f,B_i,B_j\) with the integral \(t\) above, taking \(e\le3\) if \(b\le4\), \(e=0\) otherwise.

In degree 36/37 the triangle upper bound never reaches 457 (it is at most 454). In degree 32/33, the only cases with upper bound at least the required 345 are
\[
(b,e,f,B_i+B_j)=(8,0,1,2),(6,0,1,0),(7,0,0,1),(4,3,0,0).
\]
For \(b=6,7,4\) there exists a universal pair with different \(B_i+B_j\): there are at most three B labels in \(T\), leaving at least \(b-3\) in the five universal sites. Choose a pair including one of those at \(b=4,6\), or two at \(b=7\). So these three cases fail at some high.

For \(b=8\), an A residual has its whole squared norm two in the eight orthonormal B axes with values \(\pm1/2\). Its \(P'\) dot \(1/2\) then forces exactly three plus signs. It touches at most two Bs because the plus sign at its own label is forced and nonadjacent. At the high \(g\) there are fourteen As and six Bs, so there are at least \(14(6-2)=56\) missing A-B edges within the 21 low neighbors. Hence the triangle count is at most \(36+6\cdot21+4\cdot6+\binom{21}{2}-56=340<345\). This finishes both rows.
