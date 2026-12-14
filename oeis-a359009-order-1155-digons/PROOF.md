# At least 2,310 digons in the order-1,155 diameter-circle arrangement

**Claim.** For the convention of [OEIS A359009](https://oeis.org/A359009), \(T(1155,2)\geq2310\). The circles with diameter endpoints \(\{0,22\}\) and \(\{214,1153\}\), with vertices numbered consecutively modulo 1155, bound one of these faces. This is a lower bound at one order, not an exhaustive count, a minimum-order claim, or the first refutation of the odd-order conjecture.

A counterexample at order 235 was published earlier by Shubham Phal ([accepted submission](https://github.com/lefttosolve2/open-math-agents/pull/225166)). The [order-235 study](../oeis-a359009-first-odd-digons/) in this repository concerns that different order.

## 1. The exact regular polygon

Work in coordinates twice the original Euclidean coordinates. If \(Z_j=\zeta^j\), the doubled circle determined by vertices \(Z_i,Z_j\) has center \(Z_i+Z_j\) and squared radius \(|Z_i-Z_j|^2\). The marked polygon vertices have squared norm 4.

Use the integer denominator \(K\) and endpoint numerators \(l,u\) in [the root certificate](certificates/n1155-root-recurrence.json). For \(t\in[l,u]\), set
\[
 W(t)=(K^2-t^2)+2iKt,\qquad z(t)=W(t)/(K^2+t^2).
\]
The integer signs \(\Im W(l)^{1155}<0<\Im W(u)^{1155}\) are checked by exact powering. Continuity gives \(t_0\in[l,u]\) where \(\Im W(t_0)^{1155}=0\). The two normalized coordinates are respectively decreasing and increasing on \(0<t<K\): differentiating gives numerators \(-4K^2t\) and \(2K(K^2-t^2)\) over the common squared denominator. Endpoint comparisons therefore enclose \(z(t_0)\) in the stated seed box.

Write \(H=10^{29}\) for the high-grid scale. Each integer box \(J_j\) encloses \(H z(t_0)^j\). Indeed \(J_0\) is exact, \(J_1\) encloses the seed, and the checked directed product of \(J_j,J_1\) is contained in \(H J_{j+1}\). This proves the assertion by induction. The last real lower bound is positive; since \(|z(t_0)|=1\), zero imaginary part implies \(z(t_0)^{1155}=1\). For \(0<j<1155\) the real upper bound is strictly less than \(H\), so no earlier power is 1. This is enough to identify the set of powers as the regular polygon. In fact the cyclic labeling agrees with the usual one: \(0<t_0/K<3/1000\), so \(0<\arg z(t_0)=2\arctan(t_0/K)<6/1000\); hence \(1155\arg z(t_0)<7<4\pi\), forcing \(\arg z(t_0)=2\pi/1155\).

## 2. The two-circle crescent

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

## 3. No other carrier or mark meets the closed crescent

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

## 4. Count the dihedral images, not all digons

Cyclic shifts give 1,155 images. Reflection about the bisector of the short chord sends index \(j\) to \(22-j\bmod1155\); it fixes the short pair and sends the other pair to \(\{24,963\}\), different from \(\{214,1153\}\). The cyclic lengths are 22 and 216, so the two boundary labels cannot be interchanged in a comparison of two images. No nontrivial rotation fixes the short pair: it would exchange the two endpoints, forcing \(2\cdot22\equiv0\bmod1155\). Consequently the rotation parameter and the choice of reflection are both determined by the ordered pair of boundary labels. Distinct labels give distinct carriers: a diameter circle distinct from the polygon's own circle meets that circle in exactly its two marked endpoints, and at odd order no chord is antipodal. If two image faces were equal, both open boundary arcs of each image would lie on the same two carriers, forcing the same labels by the foreign-carrier clearance. Thus the 2,310 images are distinct digons.

The computation in this proof is the finite list of exact inequalities and partitions in the supplied integer certificate. The standalone Python replay rebuilds every interval from that data and needs no trigonometric approximation or floating-point arithmetic.
