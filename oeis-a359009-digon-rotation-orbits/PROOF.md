# A359009: each digon has a full rotation orbit

[Scott R. Shannon's OEIS entry A359009](https://oeis.org/A359009)
([primary source in OEIS's data repository](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A359/A359009.seq),
revision 23) draws the circle with diameter ij for every pair of
regular-polygon vertices. Duplicate circles are identified, and
polygon vertices and intersections are marked. One of the entry's
conjectures includes the clause “For n mod 4 = 0, T(n,2) = k*n,
k>=2.” We prove its divisibility part for all n ≥ 3, not the
lower bound on k. The [previous independent odd-order refutation](https://github.com/lefttosolve2/open-math-agents/pull/225166)
gives an odd counterexample to a different clause. Searches for
earlier proofs of the present divisibility statement did not
locate one; this is not a priority claim.

## 1. What the two edges imply

A face is a connected component of the complement of the circles.
The graph edges are the connected components of the unmarked,
nonintersection points on the circles. At such a regular point,
only one circle passes through a small neighborhood. In coordinates
with one axis normal to that circle, a sufficiently small rectangle
is split by the circle's continuous graph into two connected open
strips. Each strip belongs to a face. Thus the part of a graph edge
incident to any given face is relatively open on the edge. It is
also relatively closed (the frontier of a face is closed). It follows
that counting components of the regular part of the face frontier,
as in the Lean statement, counts the same edges.

Every frontier point is a limit of regular frontier points. Indeed,
the marked and intersection points form a finite set. Each frontier
point lies on at least one circle. If it were isolated in the
frontier, the face would be relatively open and closed in a small
punctured box around it. The box is connected, and it contains both
a point of the face (by closure) and another point of the circle
(not in the face), a contradiction. Now restrict the punctured box
to avoid all other marked and intersection points. This gives the
claimed density.

Consequently the full frontier of a digon lies on the at most two
circles carrying its two edges. A face whose frontier lies on a
chosen collection of circles equals a whole component of the
complement of just that collection: it is relatively open, and is
relatively closed away from the chosen circles, so the component
containing one of its points lies entirely in the face. Conversely
the face is itself connected.

The two carrier circles of a digon must be distinct. If the frontier
had just one carrier, the preceding argument would make the face the
whole interior or the whole exterior of that circle. For a diameter
ij and a third vertex k, the circle with diameter ik crosses the
circle with diameter ij transversely at i. The two tangent lines
are perpendicular to ij and ik, which are nonparallel because
three distinct vertices on a circle are noncollinear. So the ik
circle enters both the interior and the exterior of the ij circle.
Neither region can be a face of the arrangement. Lean verifies
the crossings by explicit perturbation on one circle and the
strict signs of the other circle's power.

## 2. The stabilizer of a digon

A rotation stabilizing a digon permutes its two carriers. The only
possible carrier centered at the polygon center is the circumcircle:
a centered diameter joins antipodal vertices, so its length is
fixed. Accordingly at least one of the two distinct carriers has a
nonzero center, and a rotation fixing both carriers is the identity.
A nonidentity stabilizer can only swap them, and its square fixes
both. Thus it must be a half-turn. The centers are then c and -c,
and the radii agree.

First the exterior face is not a digon. The arrangement is bounded,
and the complement of a sufficiently large open box is connected.
Every unbounded component meets that complement, so there is only
one unbounded face, which all n rotations preserve. But a digon
stabilizer acts faithfully on its two carriers and has at most two
elements, whereas n ≥ 3.

Now suppose a bounded digon is invariant under the half-turn.
Its sign relative to each carrier (inside or outside) is constant,
and the half-turn swaps the two signs, so the signs are equal.
If both are outside, start at a point of the face and follow a ray
perpendicular to c, in the direction that increases the absolute
transverse coordinate. The two distances to the carrier centers
increase, so the ray stays in their common exterior. The
component argument in §1 would put the whole ray in the face,
contrary to boundedness. If both are inside, the common open
lens is nonempty and convex. It contains the origin: adding
the two strict squared-distance inequalities at any point of the
lens shows that the squared norm of c is less than the common
squared radius. By §1 the lens is the face. The face containing
the origin, if there is one, is preserved by all n rotations,
again impossible for a digon. This excludes the half-turn.

## 3. A finite partition into full orbits

Every digon therefore has n distinct rotated images, and rotation
maps digons to digons. These orbits partition the digons. The
arrangement has finitely many faces. For a direct justification,
split the x-axis at the finitely many circle x-extrema and x-values
of pairwise intersections. In each resulting open vertical slab,
the circle branches present are continuous graphs with no crossings,
so their vertical order is constant. The open strips between
successive branches, and the top and bottom strips, are connected:
interpolate between continuous lower and upper boundaries, using
a fixed positive offset when there is just one boundary. Each
open face contains a point with noncritical x, and so contains
one of these finitely many strips. Finiteness follows. Summing the
sizes of the disjoint rotation orbits gives n dividing T(n,2).
The argument excludes unbounded digons, so the conclusion is
unchanged if only bounded regions are counted.

## Formal scope

The Lean geometry uses the rational Cauchy completion and the
unit powers of a faithful rotation generator. These powers give the
vertices; the proofs transport every diameter label and mark modulo n,
and construct the crossing witnesses using a third vertex. No
assumption about the number of faces or about transversality is added
to the geometric orbit theorem. `Polygon.orbit_class` proves that
a digon has an exhaustive nonrepeating list of exactly n rotated
digon faces. `Polygon.digon_count_divisible` proves that any complete,
nonrepeating enumeration of the actual digon faces has length
divisible by n. The existence of a finite global enumeration is
justified by the sweep argument above, not formalized by that
Lean declaration. The proof covers ordinary regular polygons
regardless of which primitive rotation generator indexes their
vertices.
