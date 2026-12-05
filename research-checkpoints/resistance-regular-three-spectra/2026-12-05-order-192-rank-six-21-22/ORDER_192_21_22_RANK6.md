# Order 192, degrees 21/22: rank-six spectrum excluded

This excludes the candidate with positive roots 4,16,24 and positive
multiplicities 6,33,152, with 24 low vertices of degree 21 and 168 high
vertices of degree 22. It is one case, not a full order-192 exclusion.

## High vertices have even low-neighbor counts at most ten

The diagonal of L³ at a vertex of degree e=22 is 11824, by the
Laplacian polynomial. If l is the number of low neighbors, the
standard diagonal expansion gives 276-l equal to twice the
number of triangles through the vertex. In particular l is even.
The integer Gram projector
B=L²-40L+384I-2J has squared row lengths 4 and 8 on low and high
rows. Its positive eigenvalue on the 4-eigenspace is 240.
For a high Gram row the sum of its neighbor deficits
8 minus the pairing with that row is 4*8=32. Every deficit is
nonnegative by Cauchy–Schwarz; each low neighbor has pairing
at most floor(sqrt(4*8))=5 and costs at least three.
Thus l is one of 0,2,4,6,8,10 and the high-induced minimum degree is 12.

Use H=24I-L as a second Gram matrix, with low row norm squared 3
and high row norm squared 2. Its positive eigenvalues are 24,20,8.
Write w=(sum Gram rows)/24; then (w,h)=1 on every row and ||w||²=8.
The high induced components satisfy the least-eigenvalue -2
classification. Cocktail pairs are impossible: the unit
difference direction of an attached pair has high-row energy 2,
and it has absolute low pairing 1/2 on at most 10+10 low rows.
The total energy at most 7 violates the frame minimum 8.
Thus components are ordinary line graphs or exceptional.

## Exceptional components cannot supply a high vertex with l<4

For a component of m high rows, the normalized center (the
projection of w onto its span) has squared norm at least m/24,
by Cauchy–Schwarz with the row sum. Excess above this baseline
over all components is at most 8-168/24=1.
An exceptional root component of rank r has m<=26r/4,
from the two traces of its H Gram matrix (diagonal 2 and
internal degree at most 22).

An E6 center lies in the dual root lattice and has squared
norm at most 1+39/24=21/8. The exact dominant-center fixtures
give only 4/3 and 2. The former has a 16-root slice of degree
10, contradicting minimum degree 12. The latter has a
20-root slice, fewer than the m>=24 required by the excess
bound. For E7 the dominant norms up to 1+45/24=23/8 are
3/2 and 2. The norm-2 slice has 32 roots in 16 incompatible
pairs (a root r at pairing one with c pairs negatively
with c-r), too few for m>=24. The norm-3/2 slice has 27 roots
and degree 16, so it contributes only high vertices with
l>=6. Its excess is at least 3/2-27/24=3/8.
The center fixtures are the same simple-root calculation as
in the previous E6/E7 checkpoints, with the stated norm cutoffs.

For full E8, unimodularity and evenness give center norm
squared 2 (m<=52), so the root slice allows at most 28 rows.
Its excess >=2-28/24=5/6 rules out a second E8 or coexistence
with E7. We show below that ordinary components cannot
contain a high vertex with l=0. Thus if E8 existed, every
remaining ordinary component would have H row sum at most 22.
Its center-norm requirement together with all those ordinary
rows would be at least 2+(168-28)/22>8, impossible.

## Ordinary high rows have at least four low neighbors

For an ordinary component with connected base graph, the
high row corresponding to edge uv has internal degree
d_u+d_v-2. Hence l=24-d_u-d_v. For every base edge, l=24-d_u-d_v.
If the base is nonbipartite, the connected ordinary line-graph
coordinate span is full and its center has all coordinates
1/2. Any low projection has all coordinates integral or all
strictly half-integral: integer edge sums propagate the
fractional part up to sign, and an odd cycle forces twice the
fractional part to be integral.

For a nonbipartite base on at least 13 vertices, the low projections
are integral (strict half-integers already cost more than 3).
They have at most three nonzero coordinates. A negative
coordinate needs each neighbor positive. It cannot occur at
degree at least three, and at degree two it would use all three
coordinates. Both positive neighbors then have base degree at
least 12, because every base edge has degree sum at least 14.
They are not adjacent (their positive coordinates could not
sum to 0 or 1 on an edge), and their stars less the two canceled
edges yield at least 22 high neighbors, beyond low degree 21.
Negative coordinates therefore occur only at leaves. In particular
every nonleaf receives nonnegative coordinates from all low rows,
and its base degree is at most 12 because the sum of its high
and low coordinate contributions is 24/2=12. This also bounds
the leaf degrees. Thus l=0 would need degrees 12,12, which give
at most 121 high-only triangles rather than 138. If l=2 the endpoint
degrees are 10,12 or 11,11 up to order and the high-only triangles
are at most 100 (two star counts plus common base neighbors).
A low neighbor of the edge contributes at most thirteen mixed
triangles: both endpoints are nonleaves with nonnegative
coordinates, exactly one is selected, at most eleven other
edges meet that center, and at most two further selected
coordinates add adjacency at the opposite endpoint. The low-low
triangle adds at most one, making at most 127 total, below 137.

For a nonbipartite base on at most 12 vertices, l=0 is impossible
by degree bounds. The l=2 case requires a 12-vertex base and two
universal endpoints (degrees 11 and 11). Its high-only triangles
number 100. Any low adjacent to that edge contributes at most
twelve mixed triangles: for an integer projection choose one
endpoint and at most two extra coordinates as above; for a
half-integral projection, all entries are ±1/2 and their squared
norm already equals the entire low row norm 3. Its pairing with w
is 1, forcing four negative coordinates and eight positive,
including both endpoints. Exactly twelve of the twenty other
star edges have both coordinates positive. Hence 100+24+1<137.

For a bipartite base, l=0 would require endpoint sum 24, and
its high-only count (two star binomials) would have to equal 138.
No integer endpoint pair does so. If the base has at most 16
vertices, l=2 is impossible by endpoint degree sum. It remains
to consider l=2 in a larger bipartite base.

Use the integer-potential variance argument of the preceding
large-bipartite checkpoint. The representational coordinates
of each low row can be taken as integers off at most three
vertices, without changing any edge sums. The same negative
degree-two argument applies: a negative with degree two needs
two positive stars of degree at least 12, giving 22 neighbors.
Thus negatives only occur at leaves. Positive coordinates are
at most 1: for a positive coordinate >=2, every neighbor would
be a negative leaf; connectedness would then make a base with
at most three vertices. Consequently all vertices except
leaves have nonnegative 0/1 coordinates. Let A,B be the row
sums of the uncentered coordinate representation per part,
so A+B=24. If both parts have at least two nonleaf vertices,
the frame-energy bound on their coordinate differences gives
A,B>=8. At an edge with l=2 both endpoints are nonleaves
(a leaf would require degree 21 on the other endpoint,
whose high-only triangles already exceed 137). Their degrees
a,b satisfy a<=A, b<=B. With x=A-a and y=B-b, the two-star
and mixed baseline is
binom(a-1,2)+binom(b-1,2)+x(a-1)+y(b-1).
This is an upper-bound baseline: it can rise by at most five
(two additional positive stars at each of the two lows, and one
low-low triangle), while cancellations by negative leaf coordinates
can only lower it. The exact table checks that even the upper bound
is below 137 for every A,B,a,b in range.

If one part has at most one nonleaf, the base is either a star or
has one bridge in that part adjacent to every vertex in the
opposite part. Any leaf edge in the base forces the opposite
degree to be 13,15 or17, since base degree sum is 14..24 even
and the high-only triangles forbid higher degrees. A star thus
has no l=2 edge. In the one-bridge case, a leaf in the opposite
part would force the bridge degree at least 13. Every nonleaf
in the opposite part meets the bridge and at least one leaf
from its part, so would have degree at least 13 too. That
would violate the endpoint sum bound 24. Thus either this
is a star or all b vertices in the opposite part are nonleaf
of degrees 13,15 or17. An l=2 edge can only meet the bridge
and forces b=5,7 or9. The base has m edges with 13b<=m<=17b,
and the bridge part has a=m-b+1>=12b+1 vertices. Its center
norm squared is ab/(a+b). Hence its excess cost is at least
b(12b+1)/(13b+1)-17b/24>1, impossible. This covers l=2
in every ordinary component.

Now E8 cannot occur by the budget argument above. Every
high vertex therefore has at least four low neighbors
(E7 gives at least six). At least 4*168=672 high–low edges
would be required, but the 24 low vertices of degree 21 can
supply at most 504. This excludes the stated rank-six spectrum.
