# A359009: at least two digon rotation orbits for every 4m-gon

[Scott R. Shannon’s OEIS entry A359009](https://oeis.org/A359009)
([primary source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A359/A359009.seq),
revision 23) draws the circles with diameters joining pairs of
vertices of a regular n-gon, deduplicates equal circles, and
marks polygon vertices and pairwise intersections. The clause
proved here is: “For n mod 4 = 0, T(n,2) = k*n, k>=2.”
This is a lower bound and divisibility theorem, not an exact
count, and it does not assert the other parity clauses.
No earlier proof of this lower bound was located in the sources
checked; we make no priority claim.

## 1. Adjacent-side lens, all even n >= 4

Use doubled coordinates, vertices 2 exp(2i j epsilon), epsilon=pi/n.
Write s=sin epsilon, c=cos epsilon, P=(2,0), Q=(2 cos(2 epsilon),0).
The two side circles through P have centers (1+cos(2epsilon),
±sin(2epsilon)) and radius 2s. Their two crossings are P and Q.
Let L be the intersection of their open disks, and consider any
z=(x,y) in its closure other than P,Q. Put w=P-z. Expanding the
two nonpositive powers about either intersection gives
    |w|^2 <= 4s^2*w_x - 4sc*|w_y|,
    |z-Q|^2 <= 4s^2*(x-Q_x) - 4sc*|y|.
Consequently Q_x < x < 2,
    |y| <= tan(epsilon)*(x-Q_x), |arg z| < epsilon, and
    |z|^2 = 4-4w_x+|w|^2 < 4.
Also w_x-cot(epsilon)*|w_y| is strictly positive, since |w|>0.
For n=4 the same argument for |arg z| uses Q_x=0 and the strict
inequality from |z-Q|>0 in the second power bound.

The circumcircle cannot meet z because |z|<2. Any other chord has
short cyclic length d<n/2, positive d, center angle alpha congruent
to d*epsilon modulo 2*epsilon, center radius 2 cos(d*epsilon),
and circle radius 2 sin(d*epsilon). Take |alpha| in [0,pi].

* If |alpha|=d*epsilon, the chord is incident to P. The two d=1
  possibilities are the defining circles. Write C=cos(d*epsilon),
  S=sin(d*epsilon). For d>1 the power at z is
      |w|^2 - 4 S^2*w_x +/- 4 S C*w_y.
  Since C/S <= c/s and S>s, the positive
  quantity w_x-cot(epsilon)*|w_y| and the first lens bound imply
  this power is strictly negative.
* If |alpha|<d*epsilon, the angle lattice gives
  |alpha|<=(d-2)*epsilon, and then d>=2. With theta=arg z,
  the circular separation delta from alpha to theta is <d*epsilon.
  At radius 2, the power is
      4[1+cos(2d*epsilon)-2 cos(d*epsilon) cos(delta)] < 0.
  As radius increases from |z| to 2 the power is nondecreasing:
  both radii are at least 2 cos(d*epsilon), because
  |z|>=x>Q_x=2cos(2epsilon). Equivalently the difference in
  powers factors as (2-|z|)(2+|z|-4cos(d*epsilon)cos(delta)).
  Thus the actual power is negative.
* If |alpha|>d*epsilon, it is at least (d+2)*epsilon. At Q, the
  smallest possible power occurs at |alpha|=(d+2)*epsilon, where
  the power divided by 4 is
      cos^2(2epsilon)+cos(2d*epsilon)
        -2cos(2epsilon)cos(d*epsilon)cos((d+2)*epsilon)
      = sin(2epsilon)sin((2d+2)*epsilon) >= 0.
  Put c_d=cos(d*epsilon), and write h=x-Q_x>0. Subtracting the
  power at Q and using |y|<=tan(epsilon)*h gives the lower bound
      h [x+Q_x - 4 c_d (cos(alpha)+|sin(alpha)|tan(epsilon))].
  For |alpha| between (d+2)*epsilon and pi,
      cos(alpha)+|sin(alpha)|tan(epsilon)
          = cos(|alpha|-epsilon)/cos(epsilon)
          <= cos((d+1)*epsilon)/cos(epsilon).
  Both cosines in c_d*cos((d+1)*epsilon) are nonnegative, and
  they are bounded respectively by cos(epsilon) and
  cos(2epsilon). Therefore the bracket is at least x-Q_x=h>0.
  The power at z is strictly positive.

Every foreign carrier hence misses the closed lens except possibly
at P or Q. Other polygon vertices do not meet it because their norm
is 2. The interior is connected by convexity, cannot connect past
either defining carrier, and its regular boundary has exactly
two arcs. This is a genuine digon.

## 2. Origin lens for n=4m

For this section use unit circumradius. Put n=4m and write
epsilon=pi/n. Span-m chords give n circles
through the origin, centered at radius 1/sqrt(2), at angles with
spacing 2epsilon. Take a pair whose centers have angular separation
pi-2epsilon; rotate the angular coordinate so they are at
+/- (pi/2-epsilon). Write R=1/sqrt(2). Their lens has endpoints 0 and
(2R sin(epsilon),0). To see this, the powers of the two circles
at a point of radius r on the ray of angle phi are
r(r-2R cos(phi ± (pi/2-epsilon))). Both powers are nonpositive
at a nonzero point just when both cosines are positive and r
does not exceed twice R times the smaller cosine. This forces
|phi|<epsilon; the smaller cosine is sin(epsilon-|phi|).
In particular the maximum radius in the lens is 2R sin(epsilon),
attained only at the nonzero endpoint.

On any ray with |phi|<epsilon the selected centers lie strictly
within its forward open semicircle, and the immediately next
center beyond each is outside: the next angles are
±(pi/2+epsilon), since the centers are spaced by 2epsilon.
Every other positive-projecting center therefore has strictly
smaller absolute angular separation than the worse of the two
selected centers and hence strictly larger projection. A
through-origin circle on that ray is met away from the origin
exactly at twice its projected center, so such a circle misses
the closed lens at every nonzero point apart from possible
endpoints. Centers with nonpositive projection contribute no
nonzero intersection.
 
Any circle whose short span d differs from m has distance to the
origin at least |cos(d epsilon)-sin(d epsilon)|
= sqrt(2)*|sin((d-m)epsilon)| >= sqrt(2)*sin(epsilon), which is
the maximum radius of the lens, achieved only at its nonzero
endpoint. This also excludes polygon marks on arcs. The lens
therefore yields a second type of digon. For n>=8 its carriers
have span m>=2, distinct from the span-1 orbit of §1.

## 3. Square exception

For n=4 the two lenses above are in the same orbit. In doubled
coordinates take the crescent inside the side circle with center
(1,1) and radius sqrt(2), outside the circumcircle of radius 2.
Its endpoints are (2,0),(0,2). Within the side disk both x-y and
y-x are at most 2, with equality only at the corresponding
endpoint, by Cauchy-Schwarz. The adjacent side circles have
powers |z|^2-2(x-y) and |z|^2-2(y-x), strictly positive on the
closed crescent away from the endpoints. The opposite side circle
has power |z|^2+2(x+y)>0 there since the chosen side disk satisfies
2(x+y)>=|z|^2. There are no other polygon marks in the closed crescent: the two
remaining vertices fail the chosen side-circle inequality.

For completeness, in coordinates U=x+y and V=x-y the closed
crescent has slices
```
|V| <= 2,
sqrt(8 - V^2) <= U <= 2 + sqrt(4 - V^2).
```
Indeed the disk condition is (U-2)^2+V^2<=4, which forces U>=0,
and the lower bound 2-sqrt(4-V^2) from that disk never exceeds
sqrt(8-V^2). For |V|<2 the two displayed endpoints are strictly
ordered: squaring the nonnegative right endpoint gives
8-V^2+4 sqrt(4-V^2)>8-V^2. The open crescent is given by strict
inequalities; it is connected by interpolating the vertical
parameter V and the relative position in the interval. Taking
limits in this parametrization gives exactly the closed set
above, with the two slices shrinking to singletons at V=±2.
Thus precisely two open arcs remain when the two tips are removed.
As the two defining power signs cannot change in a connected
component of the complement, the crescent is itself a face.
It is a bounded digon whose frontier does not contain the origin.

## 4. Counting the rotations

For n>=8 in the case 4|n, §1 has Q_x>0, so the adjacent lens
avoids the origin even on its frontier. For n=4 use §3 instead.
Section 2 gives a digon whose frontier contains the origin in
both cases. Rotations preserve this property, so the two rotation
orbits are disjoint. Every digon has a full n-element rotation
orbit by the argument below, giving T(n,2)=kn with k>=2.

### Full rotation orbits

The regular part of a face frontier (points on just one carrier
away from marks) is a union of complete graph edges. To see this,
a small rectangle at such a point meets just its carrier, which
is locally the continuous graph of a function in tangent-normal
coordinates. The two open strips separated by the graph are
connected. Incidence with any given face is therefore relatively
open on a graph edge; it is relatively closed because the
frontier is closed. Every frontier point is a limit of such
regular frontier points: otherwise it would be isolated after
shrinking a small disk to avoid the other finitely many marks
and intersections. The punctured disk is connected, and would
be partitioned into its points in the face and its points
outside the closed face, both open and nonempty (the complement
contains nearby carrier points). This is impossible.

A face whose whole frontier is on specified carriers is a whole
component of their complement. Within the complement it is
both open and closed and connected. For a digon this puts its
frontier on at most two carriers. There must be two distinct
ones: a face supported by a single carrier would be its entire
interior or exterior. But choosing a third vertex k for its
diameter ij makes the ik carrier cross it at i (their tangent
lines are distinct, since three polygon vertices are
noncollinear), so neither entire region is a face.

A rotation preserving a digon permutes these two carriers and
acts faithfully on the pair, since at least one has nonzero
center. The only centered carrier is the circumcircle, where
present. The unique unbounded face is invariant under every
rotation, since the exterior of a sufficiently large disk is
connected and meets every unbounded face. It cannot be a digon
when n>=3. A bounded digon could therefore have at most a
half-turn as a nonidentity stabilizer. Such a turn swaps the
two carriers; their centers are opposite and their radii equal.
The face has the same sign relative to both. If outside both,
a ray perpendicular to the line of centers in the direction
increasing the absolute transverse coordinate stays outside
both, so its component is unbounded. If inside both, their
intersection is a convex lens containing the origin (add
the two strict squared-distance bounds to see that the norm
of a center is less than the radius). The face would then
contain the origin and be preserved by all rotations. Neither
case is possible. Thus the stabilizer is trivial.

Finally there are finitely many faces: split the horizontal
axis at all carrier horizontal extrema and pairwise intersection
abscissas. In each open vertical slab the present circle
branches are disjoint continuous graphs, with fixed vertical
order. The strips between them, including the unbounded top
and bottom strips, are connected by interpolation of their
vertical coordinate relative to the boundaries. All faces are
open, so each contains a point in some noncritical slab and
therefore one of these finitely many strips. This proves
finiteness and allows the orbit sizes to be summed.

## Formal statement and scope

In Lean, `OrderedPhase.two_orbits_all` proves that for any
positive m the length of a complete, nonrepeating list of the
actual digon faces of the regular 4m-gon is k*(4m), with k>=2.
The exact ordered half-angle grid is supplied through
`OrderedPhase m`. An ordinary regular polygon realizes this
interface via z(j)=exp(i*j*pi/(8m)) in unit coordinates; the
phase constraints express periodicity, multiplication, and
the order of the half-angle grid. The Lean proof uses the
rational Cauchy completion and this interface but does not
construct the trigonometric grid or the finite global
enumeration from first principles. Both are supplied by the
ordinary polygon construction and the sweep argument above.
The angle intervals in the hand proof are implemented by
exact ordered-phase comparisons. The finite Python checks
are independent regressions, not the all-order proof.
