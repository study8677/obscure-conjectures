# Excluding 26 highs in ordinary nonbipartite rank nine

Use the [cap of 26 and ordinary-coordinate budget](../2026-12-07-order-325-rank9-cap26/PROOF.md). If \(m=26\), the complement of the nine-site base has ten edges, all its degrees even. Since the complement degree is then at most eight, every base site has even degree; it has positive degree by connectedness. In fact each base degree is at least two. An integral low has at most two signed unit marks (three use its full norm with a noninteger \(P\) dot), and a negative mark would require positive marks at at least two neighbors, so no integral negative marks occur. Two-mark supports are unique and forbidden within every half negative set as in the earlier proof.

Let \(z,a,b,c,d,f\) count half lows with negative sets of sizes \(0,1,2,3,4,5\), respectively. No set repeats, and larger sets are impossible since a six-clique in the complement would take fifteen edges. Let \(U\) be the number of distinct pairs in the union of the negative sets. Write \(A\) for the number of ordinary one-mark lows. The earlier coordinate budget is
\[
9M/2\le72+A+\Delta,\qquad
\Delta=\tfrac92 z+\tfrac72 a+\tfrac52 b+\tfrac32 c+\tfrac12 d-\tfrac12 f-2U.
\]
Here \(M=35,39\). Earlier residual bounds give \(z\le1\), \(a\le3\), and \(z\) and \(a\) cannot both be positive (the residuals would need to be opposite, with incompatible \(P_\mathrm{out}\) dots). In particular their combined contribution is at most \(21/2\).

Recall the one-mark sign groups relative to any half low \(w\). If a size-six group occurs, the opposite sign at every other site is excluded, so \(A\le60\). Otherwise each group has at most five. At a negative site of \(w\) the only allowable sign is the nonadjacent one, and at a positive site precisely one sign is nonadjacent. Thus, if \(j\) is the number of negatives of any half low, then
\[
 A\le \max(60,90-5j).
\]
Also, if \(w\) sees \(e\) component highs, then at most \(L-e\) one-mark lows are adjacent to it and there are at most \(9\cdot5\) nonadjacent ones in the no-full-group case. Hence \(A\le\max(60,45+L-e)\). In particular, if there is an empty- or singleton-negative half, it has \(e\ge26-8=18\); then \(A\le60\) in degree 32/33 and \(A\le63\) in degree 36/37.

## Negative sets of size at most three

All pair-negative residuals have squared norm \(3/4\) and \(P_\mathrm{out}\) dot \(-1/4\). Two distinct residual directions have mutual dot \(-1/4\), while the same residual occurs only for disjoint pairs. There are at most three distinct directions, since four would sum to zero despite their negative \(P_\mathrm{out}\) dot. The identical direction facts hold for triple-negative halves (now with common dot \(+1/4\)): equal residuals require their negative triples intersect in at most one site, and distinct residuals dot to \(-1/4\), by the possible ordinary dots at distances two, four and six. Thus any ordinary pair occurs in at most three negative triples, and \(c\le U\le10\). Each negative triple contains at most one selected pair-negative set: such a subset forces antipodal residual, and two overlapping pairs could not have equal residual. So each triple contributes at least two pair incidences outside the \(b\) selected pairs, and \(U\ge b+2c/3\).

It follows that \(\Delta\le 21/2+b/2+c/6\). If \(z+a>0\), use \(A\le63\), \(b\le10,c\le10\) in the degree-36/37 row, or the sharper \(A\le60\) in degree 32/33, to get a strict contradiction in either row. Otherwise, if \(c=0\), some pair-negative half exists and \(A\le80,\Delta\le5\), giving \(157<9M/2\). If \(c>0\), then \(A\le75\) and \(\Delta\le5+10/6\), again too small.

## A negative set of size at least four

The complement contains a \(K_4\) on those sites. Its vertices each have degree three inside it and must gain odd positive degree outside. With only four edges left, each gains exactly one, and every outside degree must be even. Thus the whole complement is either \(K_5\) with four isolated sites, or \(K_4\) with two satellites, each attached to a disjoint pair of the four central sites (and three isolated sites). In the first shape any one pair residual direction can occur on at most two disjoint pairs, and in the second at most three. Thus \(b\le6\) or \(9\), respectively. In the \(K_5\) shape each triple residual direction can carry at most two triples: three triples on five sites with pairwise intersection at most one would need at least six sites (the union has size at least \(9-3=6\)). Thus \(c\le6\) there.

For complement \(K_5\), if \(f=1\) then no four-negative half can occur, because its set would be contained in the five-set and the ordinary dot \(7/4\) would force opposite residuals despite their positive \(P_\mathrm{out}\) dots. So \(U=10\), \(A\le65\), and \(\Delta\le14\) using \(b\le6,c\le6\). This gives \(72+65+14<9M/2\).

Now in the same shape let \(d\ge1\) and \(f=0\), so \(A\le70\). Distinct four-sets in the five-clique intersect in three, forcing residual dot \(-1/4\), so \(d\le3\) by the sum with their common positive \(P_\mathrm{out}\) dot. A selected triple cannot be contained in a selected four-set (the distance-one antipode obstruction), so it contains every excluded vertex of the selected four-sets. If \(d\ge2\), then \(c\le3\) and \(U\ge9\) from the union of two selected four-sets. Thus \(\Delta\le21/2+15+9/2+3/2-18=27/2\). If \(d=1\), let \(s\le4\) count the distinct central sites used by the selected triples along with the site's excluded vertex. Then \(c\le\binom s2\), \(U\ge6+s\), and
\[
\Delta\le21/2+15+(3/2)\binom s2+1/2-2(6+s)\le15
\]
for \(0\le s\le4\). Either bound gives \(72+70+\Delta<9M/2\).

In the satellite shape there is just one four-set, so \(d=1,f=0\). Its selected triples cannot be contained inside that four-set, so \(c\le2\), one possible triple for each satellite. Since \(b\le9\), \(U\ge\max(b,6)\) gives \((5/2)b-2U\le9/2\). If \(a=0\), use \(z\le1\) to obtain \(\Delta\le9/2+9/2+3+1/2=25/2\), and use \(A\le70\). If \(a>0\), use the singleton-negative neighbor bound \(A\le60\) or 63 and \(\Delta\le21/2+9/2+3+1/2=37/2\). Both alternatives give strict contradiction. This excludes order 26, so the even order is at most 24 in either row.
