# The exact order-1155 count

Let the vertices be the powers of the positive primitive 1155th root of unity. In doubled coordinates the circle associated to i,j has center Z_i+Z_j and squared radius |Z_i−Z_j|². We count bounded complementary components with two whole regular boundary edges, where a regular point lies on exactly one circle and is not a marked vertex. We use the diameter-circle arrangement in [OEIS A359009](https://oeis.org/A359009). The chart-coordinate proof below counts bounded digons at order 1155. The final physical theorem counts all digons, without imposing boundedness in the definition, using the correspondence and exterior argument in §8. The result is one exact count, not the second-smallest odd order with a digon.

1. **Two edges imply two common corners.** A regular frontier point has a small neighborhood meeting only its carrier. The two sign sides there are connected, as one sees by straightening the circle to the graph of one continuous square root. A regular carrier component that meets the frontier therefore stays on it, and the regular frontier is dense in the whole frontier. Thus the two edges cover the frontier on at most two supporting circles. One support cannot suffice: another diameter circle crosses it at a common endpoint, meeting both sides. A carrier edge has two distinct endpoints because its singular points are a finite set containing the two antipodal diameter marks. Project either open semicircle to an interval and take the two endpoints of its maximal gap in the projected singular set. If either endpoint were on just one support, any transverse third circle at that point would meet both local sign patches of that support, contradicting that all nearby frontier belongs to it. By Appendix B, distinct diameter circles in an odd regular polygon are transverse whenever they meet, and each mark lies on several circles. Both endpoints therefore belong to both supports. Two circles have at most two intersections, so the endpoints of the two edges coincide as an unordered pair.

2. **Normalize the supports.** Each diameter label has a unique cyclic direction of length at most 577. Choose the shorter length d before the longer length e and rotate to make the first endpoints 0,d. If the other starts at k, use the midpoint reflection of the first chord to put j=2k+e−d modulo 2310 in the closed interval from 0 to 1155. This leaves precisely the integer indices of parity d+e. For each j the second start is the residue of (j+d+2310−e)/2 modulo 1155. The identical pair d=e,j=0 is excluded.

3. **Bound the corner distance.** On the shorter supporting circle the two families of points lying on diameter circles with a common endpoint alternate on a grid of angular pitch π/1155. For endpoints a,b and any vertex factor w, the point a+b+(a−b)w lies both on the support and on the carrier of a,aw: subtracting a+aw gives b(1−w), of norm |a−aw|. If w=1 the point is the marked vertex 2a. The only omission for this family is w=b/a, when the second carrier equals the support; the other family swaps a and b. In doubled angular units their radial vectors are (a−b) times the consecutive powers of the positive half-step root η=−ζ^578; the two families have opposite parity because 1155 is odd. With the two omitted points and their antipodes removed, at least one of each three consecutive grid points is still singular. A connected regular edge avoids those points. It lies in a single grid sector and its two closure points cannot be farther apart than the chord of a sector of width 3π/1155. The certificate proves the equivalent squared inequality using inner products: in a unit wedge whose bounding rays have positive dot product C, both endpoint vectors are nonnegative linear combinations of the rays. Their coefficients each sum to at least 1, by the norm identity. Their mutual dot product is at least C; hence their squared separation is at most 2−2C.

4. **Check the finite intervals.** Let r and s be the radii of the normalized circles, and D their center distance squared. Their common-corner distance L satisfies D L²=4Dr²−(D+r²−s²)². Therefore (s−r)²≤D≤(s+r)² and the quadratic 4Dr²(1−sin²(3π/(2·1155)))−(D+r²−s²)² is nonpositive. In the normalized configuration the center radii about the origin are \(P=2\cos(\pi d/1155)\) and \(Q=2\cos(\pi e/1155)\), positive on the allowed lengths, so \(D=P^2+Q^2-2PQ\cos(\pi j/1155)\). The center distance increases with normalized phase, and that quadratic is concave. Each checked row verifies the last dropped position of the lower tail, the first dropped position of the upper tail, and both ends of the dropped middle interval. Hence the supplied surviving cuts cannot omit any genuine digon supports. There are 96,383,234 normalized slots initially and 170 residual keys after the cuts and identical-pair omissions.

5. **Exclude all but the seed.** For 163 residual candidates, two certified singular points on one of the supports have opposite signs for the other support's power. Restricted to the first circle that power has a linear zero line through the common corners. Consequently the two singular points separate the two corners in cyclic order, so a connected regular edge cannot approach both corners. For six further candidates the powers of a third circle at the two corners have opposite signs. The exact sign test squares the common-corner coordinate and multiplies the two powers, with no numerical square-root branch choice. A sign change is incompatible with a connected regular edge. The only survivor is (0,22),(214,1153).

6. **A pair still needs a unique face.** In the chart aligning the centers, both corners lie at one x-coordinate and opposite nonzero y-coordinates. On each carrier a diameter mark and its antipode are excluded from the regular edge. The checked mark inequalities put the two corners on the side of this marked diameter containing the leftmost point of the circle. More explicitly, for center (b,0), mark m with m_y>0, and a corner z, write B=b−z_x and U=m_x−b. The strict coefficient checks give −B<U<B. The square difference between m_y B and U z_y is R²(B²−U²)>0, where R is the chart radius; hence m_y B+U z_y>0. Therefore the edge must stay on this same side. Its y-coordinate takes both signs near its two closure points and thus vanishes somewhere, at the leftmost point. Near the leftmost point on the small arc the large power is positive, and near the leftmost point on the large arc the small power is negative. Those are the signs on the entire face, determining precisely the connected seed crescent.

7. **Count the distinct dihedral images.** Appendix A proves that the surviving pair bounds a valid seed face, with no foreign circle or vertex in its closure. Its 2·1155 rotations and reflections have distinct ordered support-label pairs, distinguished by the shorter and longer lengths and the relative configurations after fixing the short label. Every digon was normalized to that seed by steps 1–6. The same 2310 faces therefore exhaust the arrangement's bounded digons.

8. **Return to physical faces, including the exterior question.** A regular polygon has a unique unbounded complementary component: every unbounded component meets the connected complement of a sufficiently large box. Hence the unbounded component is fixed by every rotation. The two edges of a digon have distinct supporting circles by step 1. At most one such circle is centered at the origin: for diameter endpoints on the unit circle, a zero center forces opposite endpoints and squared radius 4 in doubled coordinates. A noncentered supporting circle cannot be fixed by a nontrivial rotation; two different nontrivial rotations cannot both send its nonzero center to the same point. Thus the unbounded component cannot have only two supporting circles. The affine physical-to-chart map is an invertible linear map after a translation. It maps bounded sets to bounded sets, connected components bijectively, and regular frontier components to regular frontier components. In Lean the linear bound follows from bounding both coefficients and coordinates in a box and expanding the products; the regular-edge correspondence uses connectedness and local constancy of frontier membership along each regular edge. The seed's chart frame is nonzero for the primitive regular polygon: the chords (0,22) and (214,1153) cannot have the same center. A nonzero common center would make the four distinct unit vertices lie on both the unit circle and a translated unit circle, which meet at most twice. The first center cannot be zero since opposite endpoints 0 and 22 would make the primitive 1155th root's 44th power equal to one. Transporting the 2,310-element list therefore preserves both distinctness and completeness for the physical arrangement.

The [independent exact-interval replay](scripts/verify_exact_count_certificate.py) validates the supplied normalized windows and all 170 keys by arithmetic only, then verifies the root and seed clearance certificate. It does not certify the topological lemmas; those belong to Lean. Independent Codex CLI review status must be checked separately before Release/Zenodo.

## Appendix A. Existence and distinctness of the seed orbit

### A.1. The exact regular polygon

Work in coordinates twice the original Euclidean coordinates. If \(Z_j=\zeta^j\), the doubled circle determined by vertices \(Z_i,Z_j\) has center \(Z_i+Z_j\) and squared radius \(|Z_i-Z_j|^2\). The marked polygon vertices have squared norm 4.

Use the integer denominator \(K\) and endpoint numerators \(l,u\) in [the root certificate](certificates/n1155-root-recurrence.json). For \(t\in[l,u]\), set
\[
 W(t)=(K^2-t^2)+2iKt,\qquad z(t)=W(t)/(K^2+t^2).
\]
The integer signs \(\Im W(l)^{1155}<0<\Im W(u)^{1155}\) are checked by exact powering. Continuity gives \(t_0\in[l,u]\) where \(\Im W(t_0)^{1155}=0\). The two normalized coordinates are respectively decreasing and increasing on \(0<t<K\): differentiating gives numerators \(-4K^2t\) and \(2K(K^2-t^2)\) over the common squared denominator. Endpoint comparisons therefore enclose \(z(t_0)\) in the stated seed box.

Write \(H=10^{29}\) for the high-grid scale. Each integer box \(J_j\) encloses \(H z(t_0)^j\). Indeed \(J_0\) is exact, \(J_1\) encloses the seed, and the checked directed product of \(J_j,J_1\) is contained in \(H J_{j+1}\). This proves the assertion by induction. The last real lower bound is positive; since \(|z(t_0)|=1\), zero imaginary part implies \(z(t_0)^{1155}=1\). For \(0<j<1155\) the real upper bound is strictly less than \(H\), so no earlier power is 1. This is enough to identify the set of powers as the regular polygon. In fact the cyclic labeling agrees with the usual one: \(0<t_0/K<3/1000\), so \(0<\arg z(t_0)=2\arctan(t_0/K)<6/1000\); hence \(1155\arg z(t_0)<7<4\pi\), forcing \(\arg z(t_0)=2\pi/1155\).

### A.2. The two-circle crescent

Let \(A=Z_0+Z_{22}\), \(B=Z_{214}+Z_{1153}\), and let \(r,R\) be the squared radii of these circles, respectively. Put \(w=B-A\), \(D=|w|^2\), and \(E=D+r-R\). The high-grid interval comparisons prove
\[
 0<r<\min(D,R),\qquad E<0,\qquad E^2<4Dr.
\]
Use the invertible unnormalized chart \((X,Y)=(w\cdot(z-A),w\times(z-A))\). Here the smaller circle has equation \(X^2+Y^2=Dr\); the larger one has equation \((X-D)^2+Y^2=DR\). Their intersections are exactly \(X=u_0=E/2,\ Y=\pm h_0\), where \(h_0=\sqrt{Dr-u_0^2}>0\). Their tangent directions there are distinct because \(D>0\) and \(Y\neq0\); the determinant of the two radial vectors is \(DY\).

The open crescent \(C\) is the inside of the smaller disk intersected with the strict exterior of the larger disk. A point of \(C\) must have \(X<u_0<0\): subtract the smaller signed power from the larger to obtain \(D(E-2X)>0\). Thus \(|Y|<h_0\). At each such height the open horizontal interval of \(C\) is
\[
 -\sqrt{Dr-Y^2}<X<D-\sqrt{DR-Y^2}.
\]
To see nonemptiness, at the left endpoint the larger signed power in the chart is \(D(E+2\sqrt{Dr-Y^2})>0\); at \(X=u_0\), both powers are negative. The larger power is strictly decreasing in \(X\) throughout this interval because \(X<D\). The smaller disk lies entirely in \(X<D\) since \(r<D\), so its points cannot meet the larger circle's right branch. The two endpoints depend continuously on \(Y\), making \(C\) path connected by horizontal paths to the midpoint function and paths along that function. Its closure is the family of closed intervals for \(|Y|\leq h_0\): at an interior height any endpoint is approached from within its interval, and each interval at \(|Y|=h_0\) degenerates to a crossing approached along the midpoint function. Continuity excludes any other closure points. Thus the boundary consists of the two circle arcs and their shared endpoints.

### A.3. No other carrier or mark meets the closed crescent

For each point \(p=z-A\) of the closed crescent, \(|p|^2\le r\) and \(R\le |p-w|^2\) imply
\[
 X^2+Y^2=D|p|^2\le Dr,\qquad 2X\le E.
\]
The replay extracts integers \(M,U,V\) from the high boxes with \(M\ge0,\ U<0,\ V\ge0\) and \(H^2Dr\le M^2,\ HE\le2U,\ M^2-U^2\le V^2\). Hence \(-M\le HX\le U\) and \(-V\le HY\le V\). Inverting the chart gives
\[
 z=A+\frac{(w_xX-w_yY,\ w_yX+w_xY)}{D}.
\]
Outward interval products and positive division give the box in the certificate:
\[
 z_x\in[2065093811864,2065094989783]/10^{12},\qquad
 z_y\in[24070907094,24071799867]/10^{12}.
\]
In particular \(z_x>2\), ruling out every marked polygon vertex.

For odd \(n=1155\), every unordered pair of different vertices admits exactly one representation \(\{j,j+d\bmod n\}\) with \(0<d\le577\) and \(0\le j<n\): exactly one cyclic gap is at most 577. Such a circle has center \(Z_j(Z_0+Z_d)\) and squared radius \(|Z_0-Z_d|^2\). Partition the rotations \(j\) for each \(d\) using the blocks in [the angular certificate](certificates/n1155-shell-blocks-cert.json). The replay explicitly checks that the blocks cover every position without overlap. It excludes the singleton labels \((22,0)\) and \((216,1153)\), which are exactly the two circles chosen above. For each other block take the rectangular hull of the \(Z_j\) boxes for its rotation interval. The ordinary complex product, difference of point boxes, squared norm, and subtraction of the squared radius give a directed interval for the signed power at every point of the cap box and every rotation in the block. The replay checks a strictly positive lower endpoint or a strictly negative upper endpoint for each block. Thus all 666,433 other carriers miss the entire closure, not merely the two vertices.

Since the entire boundary of \(C\) is in the arrangement, \(C\) is both open and relatively closed in the complement. Its connectedness makes it a whole bounded component of that complement. At the two endpoints the circles meet transversely. Neither open arc contains an intersection, mark, or overlapping carrier, so each is one edge, and together they bound a digon. This uses the full family of diameter circles and marked vertices, not an arrangement with some circles removed.

### A.4. Distinctness of the dihedral images

Cyclic shifts give 1,155 images. Reflection about the bisector of the short chord sends index \(j\) to \(22-j\bmod1155\); it fixes the short pair and sends the other pair to \(\{24,963\}\), different from \(\{214,1153\}\). The cyclic lengths are 22 and 216, so the two boundary labels cannot be interchanged in a comparison of two images. No nontrivial rotation fixes the short pair: it would exchange the two endpoints, forcing \(2\cdot22\equiv0\bmod1155\). Consequently the rotation parameter and the choice of reflection are both determined by the ordered pair of boundary labels. Distinct labels give distinct carriers: a diameter circle distinct from the polygon's own circle meets that circle in exactly its two marked endpoints, and at odd order no chord is antipodal. If two image faces were equal, both open boundary arcs of each image would lie on the same two carriers, forcing the same labels by the foreign-carrier clearance. Thus the 2,310 images are distinct digons.

The computation in this proof is the finite list of exact inequalities and partitions in the supplied integer certificate. The standalone Python replay rebuilds every interval from that data and needs no trigonometric approximation or floating-point arithmetic.

## Appendix B. No tangency at odd order

Let a,b,c,d be distinct within each pair and be vertices on the unit circle. Put
\(r=|a-b|^2\), \(s=|c-d|^2\), \(D=|a+b-c-d|^2\), and \(Q=r+s-D\).
For circles with different centers, tangency implies \(Q^2=4rs\); concentric distinct circles do not meet. Work in the ring \(\mathbb Z[\zeta]/(2)\). This is not the zero ring: all elements of \(\mathbb Z[\zeta]\) are algebraic integers, and the rational algebraic integers are integers. Any sum of distinct roots is a unit in this quotient: for a nonidentity \(n\)th root \(w\),
\[
 (1-w)\sum_{j=0}^{n-1}(n-1-j)w^j=n,
\]
and the odd number \(n\) equals 1 modulo 2. A direct expansion, using \(\overline a=a^{-1}\) and likewise for the other vertices, gives
\[
 abcd\,Q\equiv (a+b)(c+d)(ab+cd)\pmod 2.
\]
The tangency identity makes the square of the left side zero modulo 2. If \(ab\ne cd\), all three factors on the right are units, a contradiction. Thus \(ab=cd\).

Squaring permutes the \(n\)th roots for odd \(n\). Rotate both pairs by a root whose square is \((ab)^{-1}\) so each pair becomes conjugates. Their centers are now on the real axis, and any tangency point lies on that axis. The two possible real-axis coordinates for the circle of a conjugate pair \(\{u,\overline u\}\) are \(2(\Re u\pm\Im u)\). Equality of such coordinates for two pairs gives two roots \(v,w\) with \(\Re v+\Im v=\Re w+\Im w\). For unit vectors their coordinates are either equal or interchanged: both coordinates solve the same quadratic, since the sum and sum of squares determine their product. The interchanged case would give \(vw=i\), impossible at odd order. Equality says the two conjugate pairs, and hence the two circles, were identical. This rules out tangency of distinct carriers.
