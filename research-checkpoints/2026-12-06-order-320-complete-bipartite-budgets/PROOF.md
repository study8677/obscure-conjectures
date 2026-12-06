# Projector-deficit obstruction to complete bipartite high components

Consider the four order-320 spectra listed in the replay ledger. Their previously established high-component reductions leave only attachment-free simple bipartite line bases. Here we only rule out certain component shapes and do not settle any whole spectrum; the following test applies to any high component of the hypothesized complete bipartite line-base form.

Write \(a<b<c\) for the three positive Laplacian roots, \(h=c-2\) for the higher degree, \(H\) for the total number of high vertices, and
\[
Q=cI-L,\qquad P=(L-bI)(L-cI)-(bc/320)J.
\]
The two degree classes are \(h\) and \(h-1\). The matrix \(Q\) is a Gram with high/low squared norms 2 and 3, and its off-diagonal entries are adjacency indicators. Also \(P\) is positive semidefinite, \(LP=aP\), and the squared norms at a degree \(d\) are
\[
p(d)=d^2+d-(b+c)d+bc-bc/320.
\]
Write \(p=p(h)\) and \(\delta=bc/320\). For distinct vertices with degrees \(x,y\), common-neighbor count \(w\) and adjacency indicator \(e\), their \(P\) pairing is \(w+(b+c-x-y)e-\delta\). The mixed \(P\) pairing is therefore at most the largest shifted integer \(M\) of magnitude at most \(\sqrt{p(h)p(h-1)}\). At a high vertex, \(LP=aP\) implies that the sum of \(p-P_{uv}\) over all its neighbors is \(ap\); each mixed neighbor uses at least \(p-M\), and each high neighbor consumes a nonnegative amount by Cauchy–Schwarz. In particular \(k(p-M)\le ap\) for mixed degree \(k\).

We also use the parity of \(k\). Connectedness gives
\[
L^3-(a+b+c)L^2+(ab+ac+bc)L-abcI=-(abc/320)J.
\]
At a high vertex with \(k\) low neighbors and \(T\) triangles through it, the diagonal of \(L^3\) is \(h^3+3h^2-k-2T\): the terms containing two copies of the adjacency matrix contribute \(2h^2+\sum_{u\sim v}d_u=3h^2-k\), and the cube of the adjacency matrix contributes \(-2T\). Hence \(2T\) equals the replay's triangle intercept minus \(k\), which must be even.

## Component obstruction

Suppose the base of one high component is \(K_{A,B}\), with \(A\) row axes and \(B\) column axes. Its highs are the \(AB\) roots \(e_i+f_j\). Their adjacency graph is the line graph of \(K_{A,B}\), so \(k=c-A-B\) is independent of the mark.

On these axes each low projection has edge sums \(x_i+y_j\in\{0,1\}\). Within either side the coordinate differences are integral by taking differences along a common neighboring axis. Both sides cannot vary: if they did, the largest and smallest edge sums, which exist because the base is complete, would differ by at least two. Thus the low's hits form an indicator mask on the rows or on the columns. An all-hit low can be assigned to either family, and the zero-hit case can be left out. In the row family, a mask of size \(u\) can be represented by \(u\) entries one and all other entries zero. The orthogonal complement of the base span is the line spanned by the signed part-ones vector: a vector orthogonal to every edge root must be constant on each side with opposite constants. Subtracting the squared component along that line gives the minimum possible squared norm \(u-u^2/(A+B)\). Thus the mask size is bounded by the maximum compatible with norm three, excluding the full size on one side once it has been assigned to the other. Denote these maxima by \(R\) and \(S\).

At a mark \((i,j)\) the number of mixed neighbors is the incidence count of row \(i\) in row masks plus that of column \(j\) in column masks. Since it equals the same \(k\) at every mark, all row incidences have one count \(r\) and all column incidences one count \(s\), with \(r+s=k\). For a pair of row axes \(i,i'\), write \(I_{ii'}\) for the number of low row masks containing both. A pair of highs in column \(j\) at rows \(i,i'\) has \(A-2\) common highs and \(s+I_{ii'}\) common lows. Consequently, with \(J_0=b+c-2h-\delta\), the sum of \(P\) deficits at the marked high \((i,j)\) over the other highs in the same column is
\[
(A-1)\bigl[p-(A-2+k+J_0)\bigr]+\sum_{i'\ne i}(r-I_{ii'}).
\]
Each row mask containing \(i\) omits at least \(A-R\) other row axes, so this sum is bounded below by
\[
D_A=(A-1)\bigl[p-(A-2+k+J_0)\bigr]+(A-R)r.
\]
The analogous lower bound on the deficits from the other highs in the same row is
\[
D_B=(B-1)\bigl[p-(B-2+k+J_0)\bigr]+(B-S)s.
\]
Each side is independently nonnegative. These two sets exhaust the high neighbors of the mark, so a necessary inequality is
\[
\max(0,D_A)+\max(0,D_B)\le ap-k(p-M).
\]
The exact replay tries all \(r\in\{0,\dots,k\}\) for each global assignment of full masks. A contradiction under either assignment is enough, since an actual graph could be described using that assignment. Its shifted-integer Cauchy bound enumerates shifts from zero through 320, which covers all shifted mixed pairings in a graph of order 320 (the shift is codegree minus a fixed nonnegative edge correction in these rows, and each row's maximum occurs in this range; the endpoints immediately outside the enumerated range are beyond the relevant positive maximum).

For example, \(K_{5,9}\) in the 37/38 row has \(k=26,R=S=4\), \(p=22\), \(J_0=-8\), and high-deficit allowance ten. Here \(D_A=4+r\) and \(D_B=106-5r\); the minimum of their separately nonnegative sum is 26. Likewise \(K_{5,11}\) is excluded by 32 versus 16 in that row. The ledger reports 62 row-and-shape exclusions from this finite screen, including cases that may also fail earlier rules. Surviving a necessary inequality does not establish realizability.

## Transfer to some biregular components

A simple bipartite \((A,B)\)-biregular component has at least \(AB\) edges: each side has at least the degree of an opposite vertex. Its edge count is a multiple of \(\operatorname{lcm}(A,B)\). Thus if \(AB+\operatorname{lcm}(A,B)>H\), its edge count must be exactly \(AB\) and it must be complete bipartite. The replay marks this additional consequence for the excluded shapes satisfying the inequality. In particular, in the degree-37/38 row a component with all edges of type \((5,9)\) or all of type \((5,11)\) is impossible without a separate completeness hypothesis.
