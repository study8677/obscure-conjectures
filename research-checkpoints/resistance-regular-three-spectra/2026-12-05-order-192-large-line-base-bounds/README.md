# Stronger bounds for large line-graph bases at order 192

For the degree-29/30 spectrum at order 192, any ordinary nonbipartite
base on at least 13 vertices is 7-regular. Every high vertex from
such a base has exactly 18 neighbors of degree 29. This strengthens
the [earlier low-neighbor bound](../2026-12-05-order-192-degree29-low-neighbor-tail),
which left l=16 or 18 in these bases. It does not exclude the full
spectrum, nor does it assert that a 7-regular base realizes it.
For both degree-21/22 spectra the same method gives at least eight
low neighbors in nonbipartite bases of order ≥13, and at least six
in bipartite bases of order ≥25.
Run `python3 scripts/replay.py` to replay the
[triangle and counting certificate](certificates/triangle-bounds.json).

## Fixed-coordinate packing

The integral low projections on this nonbipartite component have
squared norm at most 3. For two specified positive coordinates,
at most two low rows can have both. To see this, the only choices
are these two coordinates alone (squared norm 2), or these two
and one further entry ±1 (squared norm 3). For the two-coordinate
choice, distinct copies need antipodal unit residuals: the projected
dot is 2 and the full dot must be 0 or 1. There can be at most two.
A full-norm projection cannot coexist with a two-coordinate
projection of this kind, since its residual is zero and their dot
would be 2. Two full-norm projections sharing the specified
coordinates can coexist only if their third entries are in the same
position with opposite signs. This likewise allows at most two.

## Excluding l=16

Let the base degrees at the edge be a≥b with a+b=16. First suppose
b≥3. Both endpoints have nonnegative low coordinates since
negative entries would require at least three additional positive
coordinates, beyond the norm budget. Let A=16−a, B=16−b. They count
the low neighbors selecting the two endpoints, because the sum
of all row coordinates at any base vertex is 16. Here A,B≥3.

Write g for the number of common base neighbors. A low neighbor
selecting the degree-a endpoint contributes at most a−1 mixed
triangles from edges in that star, plus an extra for each additional
positive coordinate in the exclusive neighborhood of the other
endpoint. There are b−1−g possible extra coordinates. By fixed-
coordinate packing the total number of extras on this side is
at most 2(b−1−g), and likewise 2(a−1−g) on the other side.
Write e_z∈{0,1,2} for a row's potential extra count, and h_A,h_B
for the numbers of rows in each side with two extras.

A row with two extras uses its full norm budget and has zero
residual. Such a row from the degree-a side is nonadjacent to
every row selecting the degree-b side: that other row cannot have
a positive entry at the selected endpoint or at either extra
coordinate, since all three are adjacent to its own selected
base endpoint. Its full dot with the first row is therefore
nonpositive. The same holds with the roles reversed.
Thus the number of missing low-low triangles is at least
h_A B+h_B A−h_A h_B, which is at least h_A+h_B when A,B≥2.
The total extras are at most l+h_A+h_B, so after subtracting
the guaranteed missing low-low triangles the net extras are at
most l=16. They are also at most 2(a+b−2−2g) by the packing bound.

The triangle upper bound is the two high-only star binomials
plus g, the baseline mixed count A(a−1)+B(b−1), the possible
low-low C(l,2), and the smaller of the two net-extra bounds.
The exact table maximizes this at 293, short of the required
294. If b is 1 or 2, at most 16−a low neighbors select a
(their coordinate there cannot be negative). A row selecting
a contributes at most a−1+min(2,b−1), the others at most
b−1+2; the corresponding two weaker bounds also fall short.
This excludes l=16 everywhere in a large nonbipartite base.

Thus 18 is the only remaining l and every base edge has endpoint
degree sum 32−18=14. In a connected graph all such sums equal,
so an odd cycle forces degree seven on its own vertices; following
edges then forces degree seven throughout the nonbipartite base.

## The same packing tightens both degree-21/22 spectra

At nonbipartite base order at least 13, the
[previous bound](../2026-12-05-order-192-nonbipartite-bounds)
gives base degrees 3–11 and l in {6,8,10}. Now A=12−a and B=12−b.
The projections remain integral with squared norm at most 3,
so fixed-coordinate packing and the two-extra nonadjacency rule
are unchanged. A side with e exclusive positions can contain at
most two extra occurrences per position. If h rows in that side
have two extras, its potential total extras are bounded by the
smaller of 2e and `number of rows × min(1,e) + h`; this must be
at least 2h. The verifier tries every h in each side, subtracts
the forced cross nonadjacencies, and combines the resulting
upper bound with the same baseline mixed and high-only terms.

For l=6 the maximum is 131, below the 135 triangles required.
The remaining rows at l=8 or 10 have endpoint degrees 4–10.
This bound does not apply to bases of order at most 12.

## Large bipartite bases in degree 21/22 also exclude l=4

Suppose a connected bipartite base has order n≥25. The
[integer-representative argument](../2026-12-05-order-192-ordinary-line-bounds)
gives for every low projection raw integer coordinates z supported
on at most three vertices with squared norm at most three.
Projection onto the span of the edge rows removes the signed mean
along the bipartition sign vector σ; the edge sums are unchanged.
Writing t=σ·z and s=||z||², the actual projected norm squared is
s−t²/n and its residual in the complement has squared norm
3−s+t²/n. Actual projected dots are raw dots minus products
of signed sums divided by n.

**Packing transfers to these representatives.** Fix two positive
coordinates in the same part. Two-coordinate representatives have
projected mutual dot 2−4/n and residual squared norm 1+4/n.
If there are m copies of this representative, the squared residual
sum is at most m(2−m(1−4/n)); hence m≤2 for n≥25.
Two three-coordinate representatives with raw mutual dot at least
2 have full dot at least 2−18/n>1, so their extra entries must
be in the same position with opposite signs, allowing at most two.
A two-coordinate and a three-coordinate representative cannot
coexist on the specified pair: the raw dot is 2, and the maximum
absolute correction is 6/n+(3/√n)√(1+4/n)<1.

A row selecting one endpoint and making two extras has three
positive raw entries all adjacent to the other endpoint in the base.
A low neighbor selecting that other endpoint has no positive
coordinate in any of those positions, so their raw dot is
nonpositive. For a partner of raw norm squared s∈{1,2,3},
the maximum additive correction from projection and residual is
at most 3s/n+(3/√n)√(3−s+s²/n)<1. The three inequalities are
checked at n=25 (each bound decreases with n). Thus the full
dot is less than 1, so the two rows are nonadjacent.
This proves the same fixed-pair and two-extra rules as above.

**Coordinate sums on the two parts.** Every high edge has
endpoint degree sum even and at least 14. The raw sum of all
rows is constant on each part (call the constants C,D), with
C+D=24 by the edge sums. If two vertices in one part have
nonnegative coordinates in every low representative, the
difference of their unit coordinates lies in the high span.
Its high-row energy is the sum of their base degrees and its
low-row energy is at most their two low coordinate sums
(since their entries are 0 or 1). The total is at most
twice their part constant. The minimum frame eigenvalue 8
therefore forces that part constant to be at least 8.

Suppose l=4. The preceding triangle table restricts the
endpoints to a+b=20 with 6≤b≤a≤14. Their low coordinates are
nonnegative. If a part contains any other vertex of degree at
least three, it too has nonnegative coordinates (a negative
entry needs at least four nonzero positions). If that part has
even degrees and no other vertex of degree at least three,
the other vertices have degree two. Their low coordinates
also cannot be negative: that would spend all three support
positions on the negative vertex and its two neighbors, both
of base degree at least 12, giving at least 22 high neighbors
to a low vertex of degree 21. Thus the part constant is at
least 8 in this case as well.

The only remaining possibility for a part without two
nonnegative vertices is one nonleaf and all other vertices
leaves (the connected base has uniform degree parity).
A neighbor of a leaf must have degree 13, by the earlier
bipartite triangle/degree table. The endpoint in the opposite
part with degree ≥6 is such a neighbor, as it has only one
nonleaf available in the given part. Thus that endpoint has
degree 13 and the sole nonleaf in the given part has degree 7.
All seven vertices of the opposite part must connect to this
sole nonleaf by connectedness. None can have degree one,
since a 1–7 edge has degree sum below 14. All therefore
have degree 13, with twelve leaf neighbors each.

If the part constant of the degree-7 vertex were below 8,
it would be exactly 7 by its nonnegative low coordinates,
which would then all be zero. Each leaf in the same part
has low coordinate sum 6. The frame minimum in its unit
difference with the degree-7 vertex requires at least eight
nonzero low coordinates at the leaf (high energy 7+1).
Thus some low representative has a negative coordinate at
each leaf. At the attached degree-13 vertex such a low row
must select it. The other part constant would be 17, so
only four low rows select any degree-13 vertex; each covers
at most two negative leaves. This cannot cover its twelve
leaves. Hence here too both part constants are at least 8.

Finally the two endpoint selection counts are C−a,D−b.
Use the same exact packing and two-extra table with g=0
and 8≤C,D≤16. For l=4 the maximum triangle upper bound
is 134, below the required 136. This proves l≥6 in every
bipartite base of order at least 25.

For the degree-29/30 spectrum the same large-bipartite proof gives
l≥8 whenever **each** part has at least two vertices of degree
at least three. Those vertices have nonnegative low coordinates,
so the two constants now satisfy C+D=32 and 8≤C,D≤24. At l=4
or 6 both endpoints have degree ≥5 because the base maximum is
21, so their selection counts are again C−a and D−b. The exact
table gives maxima 282 and 289, below the required 300 and 299.
No l≥8 assertion is made for large bipartite bases lacking the
two vertices specified in either part.
