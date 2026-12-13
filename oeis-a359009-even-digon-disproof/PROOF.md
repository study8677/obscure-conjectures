# Proof of the counterexample

[OEIS A359009](https://oeis.org/A359009) defines an arrangement
using the circle with diameter \(ij\) for every pair of vertices
of a regular polygon. The clause addressed here reads: “For
n > 2 and (n-2) mod 4 = 0, T(n,2) = n.” The proof concerns
connected bounded faces with two edges, not merely pairs of
intersecting circles.

## 1. Arrangement and actual regular polygon

The plane in Lean is two copies of the ordered Cauchy completion of
the rationals. All intervals and contiguity claims refer to this
plane, not to a raster or representable floating-point coordinates.
The vertices are powers of a point on the unit circle of exact
multiplicative order 106, so they form a regular 106-gon.
Similarity normalization does not change the answer.

The construction uses stereographic coordinates
\(((K^2-t^2)/(K^2+t^2),\,2Kt/(K^2+t^2))\), \(K=10^{32}\).
The imaginary part of the 53rd power of the numerator changes
sign at the consecutive integers
2964634741599244334374142493251 and 2964634741599244334374142493252.
The intermediate value theorem for the rational completion supplies
a parameter inside that bracket. The resulting unit point has 106th power one. Exact
root-interval induction proves that powers 1 through 105 are
not one. In ordinary real coordinates the parameter satisfies
\(0<t/K<0.03\), so its positive rotation angle \(2\arctan(t/K)\)
is less than \(0.06<4\pi/106\). Of the 106th roots of unity the
only one with this nonzero angle bound has angle \(2\pi/106\);
thus the power labels are in cyclic order. The Lean construction
does not assume trigonometric functions or floating-point roots.

## 2. The two-edge seed face

Use doubled Cartesian coordinates. Let \(A,B\) be the respective
centers of the circles whose diameters are \((0,5)\) and \((10,74)\),
with squared radii \(r,R\). Put \(w=B-A\), \(D=w\cdot w\), and
\(u=(D+r-R)/2\). With the scaled orthogonal chart
\(X=w\cdot(Z-A)\), \(Y=w\times(Z-A)\), their squared radii are
\(Dr,DR\), and their centers are \((0,0),(D,0)\).
The verified inequalities give
\[
 D>0,\qquad u<0,\qquad h^2=Dr-u^2>0.
\]
The points inside the short disc and outside the long closed disc
form one bounded crescent. For \(|Y|<h\), its horizontal interval is
\[
  -\sqrt{Dr-Y^2}<X<D-\sqrt{DR-Y^2}.
\]
The long-disc power is the short-disc power plus \(2D(u-X)\).
An interior point outside the long disc therefore satisfies
\(X<u<0<D\), forcing
\(|Y|<h\). For such heights, at the left short-disc endpoint the
long-disc power is positive; at \(X=u\) it is negative. It is
strictly decreasing for \(X<D\), so its unique zero in between
is the displayed left branch of the long circle.
At \(Y=\pm h\) both endpoints are \(X=u\). Interpolation in the
height and the fractional horizontal position gives paths joining
any two interior points. The same graph formulas describe the
closure and its two open arcs.

Every other diameter circle misses this entire closed crescent.
The verified chart enclosure uses the intervals
\[
 [-472282417660,-472266219576]\,10^{-12}
 \quad\text{and}\quad[-3911539302,3911539302]\,10^{-12}.
\]
For each other center \(C\), with squared radius \(T\), compute
the inclusive range of
\[
  (X+w\cdot(A-C))^2+(Y+w\times(A-C))^2-DT .
\]
It is strictly positive or strictly negative. This expression is
\(D\) times the circle power of \(Z\). All 5,563 remaining defining
chords are tested, including repeated descriptions of the unit
circumcircle from antipodal endpoints. Everything in the
arrangement counts distinct geometric carrier functions, not
duplicate labels. The actual polygon vertices are marked and
are not inside this closed crescent; they lie on the circumcircle.

For an independent numerical route, bound \(\pi\) by the
alternating rational arctangent sums in Machin's formula and bound
sine and cosine by alternating Taylor tails. Round all interval
endpoints outwards. The cap lies in the intersection of the ball
centered at the extreme point of the short circle away from the
long center and the narrow box aligned with the center line.
These follow from \(X\le u\) and the short-disc inequality.
The checker tests the ball first and uses direct interval evaluation
of circle power in the box for the remaining seven labels. It
performs the same checks for the reflected seed. See
[the exact replay](VERIFICATION.md) for the resulting strict margins.

In the formal topology, box-relative openness and sequential
relative openness are proved equivalent, as are box closure and
sequence closure. Continuous sign of circle power cannot change
on a connected subset that misses that circle. Thus the bounded
open crescent is a connected component, not just a path drawn
in a region. The open arcs are precisely the regular points in
its frontier. On a connected set of regular points, a carrier
cannot switch to a different one: for a chosen carrier power \(f\)
and the product \(g\) of the remaining powers, \(f^2-g^2\) would
otherwise change sign without zero. Hence the open arcs are
actual connected edges. The two corners are not regular points,
and no third edge is in the frontier.

## 3. The 212 faces are different

Rotation through each vertex step preserves the arrangement,
and reflection \(j\mapsto5-j\bmod106\) preserves the short chord
while replacing the long chord by \((37,101)\). These
transformations transport boundedness, connected components,
regular edges and frontiers in the same formal topology.

There are 106 different short chords in the orbit. Their cyclic
length is 5 and every long chord has cyclic length 42. At a
regular point of either seed arc, exactly its supporting circle
vanishes. If two transported faces coincide, the boundary points
of each pulled back to the other seed lie in its closed crescent,
which no foreign chord can meet. Their short labels must therefore
agree, and likewise the long labels. The two different long
chords for each short chord and the 106 different short chords
give 212 distinct faces. This is the conclusion of
N106.at_least_212_distinct_bounded_digons_106.

The certified result contradicts \(T(106,2)=106\). No claim
is made about the exact even-order count, or about the separately
published odd-order result.
