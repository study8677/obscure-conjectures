# First odd order and exact count of diameter-circle digons

For each integer $n\ge 3$, place the vertices $p_j$, $0\le j<n$, counterclockwise on a unit circle. Draw every circle with diameter $p_i p_j$, $i<j$. Arrangement vertices are intersections of at least two carrier circles. Edges are connected components of each carrier minus these vertices. Faces are connected components of the complement. Count a face as a digon when its frontier contains exactly two distinct edges. We prove the statement for all faces, including the exterior, then show that every counted digon is bounded. Thus restricting to the bounded-face convention of A359009 gives the same answer.

**Claim.** For odd $3\le n<235$ the digon count is zero. At $n=235$ it is exactly $470$, and all of these faces are bounded.

The odd conjunct in [OEIS A359009, revision 23](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A359/A359009.seq) reads, “For odd n, T(n,2) = 0.” This is the only conjunct considered here. The nonzero witness at 235 was already proved by shubhamphal: see the [merged contribution](https://github.com/lefttosolve2/open-math-agents/pull/225166) and its [pinned Lean source](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/99f77fe/proofs/oeis-a359009.lean), whose conclusion is nonvanishing, not a first-order or exact-count theorem. The scope here is the lower-order exclusion and the exact count, not a claim to that original counterexample.

## The exterior chamber and the bounded-face convention

There is a unique unbounded chamber: all carrier circles lie in a
large disk, and every unbounded chamber meets the connected exterior
of that disk. The rotations through multiples of one polygon step
therefore preserve the unbounded chamber. For odd order, no diameter
circle has center at the origin, since that would require an
antipodal pair of polygon vertices. A nonidentity rotation moves
every carrier center. It cannot preserve any edge, since two
distinct circles meet in at most two points and cannot share an
open arc. Consequently any orbit of edges on the exterior frontier
has full size $n$. At $n\ge 3$ the exterior frontier cannot have
exactly two edges. This also explains why testing the exterior
chamber does not alter the OEIS count.

## From literal two-edge faces to circle pairs


For two circles meeting in distinct P,Q, a third circle whose powers
at P,Q have opposite strict signs meets the interior of every one
of the four arcs joining P and Q. This forbids every digon between
the two circles. Define the power of a diameter circle from unit
endpoints a,b as F(z)=|z|²−(a+b)·z+a·b.

The arrangement is a connected plane graph: circles attached to
chords with a common endpoint meet, and arbitrary chords can be
connected by such a chain. Every edge goes between distinct vertices
and is non-bridging: it is part of a circle, and there are at least
three vertices on each circle. Indeed, for a chord ab choose a third
polygon vertex c. The circle on ac meets the ab circle at a and at
the perpendicular projection of a to bc. They are distinct because
a,b,c are not collinear. The projection is not b or c: a right
inscribed angle would give an antipodal pair at odd n. The circle
of diameter ab meets the outer unit circle only at a,b (it is not
the outer circle), so the projection gives a third vertex. A boundary
edge cannot appear twice on the same face because the two sides of
its defining circle lie in disjoint parts of the complement. A face
with exactly two boundary edges must therefore be a two-edge cycle
with two distinct vertices, contributed by two different circles:
two arcs from one circle would give the whole circle and conflict
with its having at least three vertices. Two different circles with
two common points are transverse.


The following local argument also handles possible higher-valence intersection vertices. It does not assume that the odd arrangement is simple.

1. Every carrier has a nonzero radius. Centers are distinct, so any two carriers meet in at most two points, and the singular point set is finite. After puncturing a carrier at a singular point, stereographic projection identifies each regular edge with a gap between consecutive singular parameters. Since each carrier has at least two singular points, each edge has two distinct ends.
2. At a regular boundary point, one can choose a small rectangular neighborhood with no other carriers. The chamber is locally on one of the two sides of the carrier, as the sign of its power is constant within the connected chamber. Points on the same side sufficiently near the regular boundary point are all in that chamber. Inside a carrier this follows from convexity. Outside, choose a nearby point on the outward radius. Segments from that point stay outside whenever their cross term in the quadratic norm is greater than the squared radius. This strict inequality holds in a neighborhood. The same segments approach nearby points on the carrier, showing that regular boundary membership is open along the edge. It is closed along the edge by closure, so it holds along the whole edge.
3. Suppose the endpoint p of a frontier edge E is not in the closure of any other frontier edge of a two-edge face. Choose a sufficiently small box about p to exclude the other frontier edge and all singular points except p. Use a small circle centered at p whose radius is the distance to an appropriate point z of E. It meets E exactly at z. In stereographic coordinates with pole p, the squared distance from p is 4r/(1+t²), with r the carrier squared radius. E is a one-sided ray at the pole: the second possible point has parameter -t, which is outside the ray for sufficiently large |t|. The small circle is contained in the box and does not contain p; hence it meets the entire chamber frontier only at z.
4. The link circle crosses the carrier transversely at z when its squared radius is strictly between 0 and 4r. Indeed, put d=z-p and n=p-c with c the carrier center. Since p and z lie on the carrier, 2 dot(d,n)=-norm(d). If the tangent cross term dot(quarter(d),n) were zero, the norm decomposition would give norm(d)²=4r norm(d), forcing norm(d)=4r. Therefore a sufficiently small positive and a sufficiently small negative stereographic variation along the link have opposite powers on the carrier. By the local chamber property, one of those link points is in the chamber and the other is outside.
5. A circle with one point removed is connected by stereographic projection. On that punctured link, chamber membership and its complement would both be open if there were no further frontier point. Step 4 contradicts connectedness. Thus the other frontier edge must also have p in closure. Apply this at both ends of E. The two frontier edges share both corners and, because every carrier has at least three singular points, distinct edges sharing both corners cannot belong to the same carrier.

Consequently a two-edge face entails two carrier circles with two distinct common corners. If an extra carrier has opposite strict powers at those corners, continuity inserts another arrangement vertex on each possible boundary arc of each parent. Then the two corners cannot delimit even one unbroken parent edge, and the pair cannot support a digon.

## Two infinite families of pairs already separated geometrically

Fix a parent chord ab and an anchor a that is neither P nor Q. For
a candidate chord av, subtraction of the parent power gives
F_av(P)=(P−a)·(b−v), and likewise for Q. As v traverses the outer
circle, excluding b, the projective direction of b−v traverses
the circle of directions once at half its angular rate. For vectors
P−a,Q−a making ordinary angle alpha, the open set of directions
giving opposite power signs is one projective interval of length
alpha. This follows by rotating the first vector to angle zero:
the roots of the two dot products appear at pi/2 and pi/2+alpha
modulo pi. Thus one outer open arc of length 2alpha separates,
with v=b removed if present.

* If parent endpoints alternate cyclically, the two endpoints
  of either parent are on opposite sides of the other disk by
  Thales' theorem (minor vs major outer arc). On one parent
  circle, the two defining endpoints therefore lie on opposite
  arcs connecting P and Q. Their angles subtending PQ are
  supplementary. One anchor has alpha at least pi/2; its
  separating arc contains at least two vertices for odd n≥5,
  so removing the undefined v=b leaves a separator.
* If the diameters are ab,ac with shared a, their intersections
  are a and the projection Q described above. Use b or c as an
  anchor. The angle from a to Q viewed from either anchor is an
  inscribed angle or its supplement, a positive multiple of
  pi/n. If one is at least 2pi/n, its separating arc is at least
  two grid spacings long and has one half-grid boundary: when
  P=a, the line from a perpendicular to a−b hits the antipode
  of b (or replace b by c). So at least two vertices lie strictly
  in the arc and removing the shared vertex a suffices. If both
  angles equal pi/n, neither is a supplement (an inscribed angle
  with three distinct grid vertices is at most (n−2)pi/n).
  Therefore b and c are the immediate neighbors of a. Normalize
  their indices to −1,0,1 for b,a,c. At anchor b the outer
  boundaries of the separating arc are indices n/2−1 and n/2:
  the second is the antipode of a, since aQ lies on that symmetry
  axis. Its short open arc contains the integer vertex (n−1)/2,
  which is not a and gives a strict separation.

## Finite coverage of the remaining pairs
The Lean certificates reduce the search by the dihedral group. The independent C++ replay instead scans the unreduced anchored pairs. For a cyclically ordered noninterleaving pair, write the consecutive positive gaps as `a, b-a, c-b, n-c`, with chord endpoints `(0,a)` and `(b,c)`. Swapping the two parents and rotating lets the first chord gap be at most the second chord gap. Reflecting while swapping the endpoints of the first chord keeps its gap and swaps the two between-chord gaps. Thus a representative always satisfies `a <= c-b` and `b-a <= n-c`. It is enough to check the inclusive range `a+b <= c <= n-b+a` for each admissible `a,b`. Any tie can give more than one representative; this does not eliminate any orbit.

In this reduced range the exact certificate leaves only `n=235, (0,2),(18,140)`. All smaller odd orders are excluded. The reflection and rotation of that exceptional pair are counted at the end of this proof. The full unreduced integer scan is independently available as a cross-check.


For each nonalternating pair with four distinct endpoints, rotate
one endpoint to 0 and put the chord incident to 0 first. On four
cyclically ordered vertices 0,i,j,k there are exactly two such
pairings: (0,i) with (j,k), and (0,k) with (i,j). The third pairing
alternates. Choosing i<j<k gives 2*C(n−1,3) representatives per order,
with possible repeated rotation orbits. The replay checks this total
at every odd order separately. Across the 117 odd orders from 3
through 235 it checks 124,916,688 anchored pairs: 66,300,332 are
nontransverse, 58,616,348 have strict separators, and eight remain.
The eight are candidate pairs, not a count of faces before rotation.
Write s_X=a+b and t_X=a·b for parent X and likewise for Y. Put
d=s_Y−s_X, N=d·d, v=2(t_Y−t_X)−d·s_X, H=2N(1−t_X)−v².
Distinct chord centers give N>0: at odd order a chord midpoint
is nonzero, and the line through it perpendicular to its radius
from the origin uniquely specifies the two unit-circle endpoints.

Let J be the 90° rotation. The X-circle has center s_X/2 and
squared radius (1−t_X)/2. Subtracting its zero-power equation
from the Y-circle equation gives d·z=t_Y−t_X. Thus for
w=z−s_X/2 we have d·w=v/2 and may write
w=(v d+lambda Jd)/(2N). The squared radius condition then gives
(v²+lambda²)/(4N)=(1−t_X)/2, or lambda²=H. There are two
distinct intersections exactly when H>0, at
P,Q=(N s_X+v d±sqrt(H)Jd)/(2N). If H=0 the intersection is
a single point, not the two corners required above.

For candidate Z put S=s_X−s_Z, L=S·(N s_X+v d)+2N(t_Z−t_X),
M=S·Jd. On the X-circle, subtracting its zero power gives
F_Z(z)=S·z+t_Z−t_X. Consequently 2N F_Z(P) and 2N F_Z(Q)
are L+sqrt(H)M and L−sqrt(H)M. Multiplication gives
4N² F_Z(P)F_Z(Q)=L²−HM². A strictly negative interval
therefore verifies the separator without computing a square root.

Some formal certificates use an equivalent lower-degree expression.
Put u = S·s_X + 2(t_Z−t_X), so L = Nu + v(d·S).
The two perpendicular projections satisfy
(d·S)² + (Jd·S)² = N‖S‖². Expanding the two squares now gives
L²−HM² = N(‖u d+v S‖²−2(1−t_X)M²). Since N is positive,
an interval proving the expression in parentheses strictly negative
is also a separation certificate. When one endpoint moves within a
window, v can be evaluated as a linear expression in that endpoint:
this is just a regrouping of the displayed formula for v. The
formal development checks these identities and independently
validates the signs and labels of the chosen certificates.

The C++ scan encloses every vertex coordinate in an interval at
scale 2^-48, widening dyadic inputs first by their certified error
of at most 2^-57. Addition and subtraction round exactly on this
grid; multiplication encloses all endpoint products and rounds
outwards. Any arithmetic overflow aborts the replay. A numerical
heuristic may propose a separator but only a strict exact interval
can accept one. If the heuristic finds none, all candidate circles
are tested with exact interval arithmetic.

For the cosine generator, x=2cos(pi/m) is the largest eigenvalue
of the path tridiagonal matrix of size m−1, from the eigenvectors
sin(kj*pi/m) (1≤k,j<m). Sylvester's criterion on tI minus that
matrix tests t>x using the principal-minor recurrence.
Binary search gives a dyadic bracket of width 2^-p.
Write delta for one unit of the dyadic scale and x0 for the lower
endpoint. For the rounded recurrence B_j approximating
2cos(j*pi/m), each multiplication rounding contributes less than
delta, while using x0 instead of x contributes at most
|x−x0| |B_(j−1)| ≤ 3 delta, because the verifier checks
|B_(j−1)| ≤ 3. Thus the inhomogeneous error per step is bounded by
4 delta. The recurrence for the error uses the exact coefficient
x=2cos(pi/m). Its unit impulse at delay k is
sin((k+1)*pi/m)/sin(pi/m), whose absolute value is at most k+1
by the finite geometric-sum identity for this sine ratio.
The error is zero at index 0 and at most delta at index 1.
Superposing the initial error and all later impulses gives
j+4(1+…+(j−1))=2j²−j units at index j.

The generator applies this bound, halves to cos, and rounds its
interval endpoints outwards. For n polygon vertices it takes m=2n
and uses cosine indices 4j and n−4j for the two coordinates,
using periodicity and reflection to obtain the full table.
It verifies every stored coordinate's 2^-57 enclosure using
integers.

## Exactly 470 at order 235

The exact scan leaves eight anchored representatives at 235
and none at smaller odd orders. They are exactly the union of the two rotational orbits
represented by (0,2) vs (97,219), and (0,2) vs (18,140), restricted
to pairs containing 0. The latter is reflection of the former
under j↦2−j: the short chord's endpoints swap, while 97 and 219
map to 140 and 18 modulo 235. The two chords have unequal lengths,
so a rotation stabilizing the pair must stabilize the short chord
as a set. If it fixes either endpoint it is the identity; otherwise
its shift s swaps them and 2s=0 modulo 235, again giving s=0.
Each orbit therefore has size 235. The two orbits are disjoint:
the only rotation sending the short chord (0,2) to itself is the
identity, and the two corresponding long chords differ.

For either representative let S,L be the small and large centers
and r,R their radii. Set W=S−L, N=|W|², X=W·(z−S),
Y=JW·(z−S). The closed crescent (small closed disk outside the
large open disk) lies in the rectangle
  h≤X≤sqrt(N r²), |Y|≤sqrt(N r²−h²),
where h=(R²−N−r²)/2>0. This follows by expanding
|z−L|²≥R² and using |z−S|²≤r². The interval test shows two
transverse intersections and that this entire rectangle is strictly
outside the unit circle and misses every third circle: for center C
and radius rho, test the sign of
(X+W·(S−C))²+(Y+JW·(S−C))²−N rho².

The small-circle arc outside the large disk and the large-circle arc
inside the small disk share only their two endpoints and form a
simple Jordan curve. Write U for the open set inside the small disk
and outside the large closed disk. It is nonempty: moving slightly
inward from the interior of the first arc preserves strict exterior
membership with respect to the large disk. Its frontier is contained
in the Jordan curve, since a limit of points in U satisfies both
weak inequalities and a frontier point must have equality in at
least one. Relative to the complement of the curve, U is therefore
both open and closed. It is bounded, so the Jordan curve theorem
implies it is exactly the bounded component of that complement.

No third circle meets its closure. The two parent signs are constant
on any chamber, so the connected set U is precisely one chamber of
the entire arrangement, and its two open boundary arcs are edges
between the parent intersections. Each complementary arc of either
parent contains the corresponding defining vertices, since they are
on the unit circle and the cap rectangle is strictly outside it.
Therefore no other two-edge boundary using the same pair is possible.
Two different pairs cannot give the same face: each of its two open
boundary arcs lies on a unique carrier, as distinct circles have at
most two common points. This gives one face per pair, 235+235.
All other transverse pairs are excluded by strict separators.


## Exact certificate scope

The exact integer enumeration never accepts a floating-point sign: floating point only proposes an ordering of candidate separators. An absence check accepts a pair only if an outward interval proves the discriminant nonpositive or proves a strict separator. At 235 the interval cap certificates supply a positive existence proof for both rotational orbits, not merely an absence of separators. The reduced certificates use the same implication on entire integer index ranges using an interval hull of the changing endpoint. A checker verifies that consecutive ranges exhaust each row without a hole.

The formal results are supplied in the accompanying Lean source. Independent adversarial approval is tracked separately.
