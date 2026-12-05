# No generalized-line component in the 216 degree-15/16 spectra

The [arithmetic checkpoint](../2026-12-05-orders-216-220-screens/PROOF.md)
leaves three such spectra, all with positive roots 2,12,18.
The high/low projector diagonals are 7 and 5. The high edge,
nonedge and mixed edge codegree caps are 10, 8 and 7.
The deficit sum at a high is 14, with mixed edge deficit at
least two. The cubic diagonal formula gives T=73−k/2
for the triangle count at k mixed neighbors, so k is in
{0,2,4,6}. Hence high degree m=16−k≥10, already above the
opposite-attachment nonedge cap eight.

For an ordinary generalized-line base edge with endpoint weights
a≤b, a+b=m+2 and b≤12. The high-neighborhood edges are at
most C(a−1,2)+C(b−1,2)+(a−1), since there is at most one
cross incidence per common small-side leaf. They must be at
least T−7k. Each of the a−1 small-side highs shares at most
a−1 highs and at most k lows with the mark, so the sum of
the small-side deficits is at least (a−1)·max(0,10−k−(a−1)).
It must fit in 14−2k. Finally at a=1 one may bound mixed
triangles by m·max(0,10−(b−2))+C(k,2), since all high
neighbors are in the same star. The script leaves only
(k,a,b)=(4,2,12) or (6,1,11).

For (2,12), two highs of the large star already share ten highs,
so share no low. A low neighbor of the mark can then contribute
no mixed triangle through the big star, and at most one through
the small side. There are at most 4+C(4,2)=10 mixed triangles,
but T=71 and at most 56 are high-only. Thus this case fails.

All ordinary highs at a weight-eleven host must now be of the
(1,11) type, and there are no attachments. They form a component
K11. For every high in it, k=6 and T=70 while the high-only
count is 45. Each other high shares nine highs with the mark,
so there are at most ten mixed triangles using a second high.
There are at most fifteen using two lows. To reach 25,
both bounds are equalities. Thus every pair of star highs
shares exactly one low, and the six low neighbors of each high
form a clique. A low touching r star highs consequently has
at least r high neighbors and 5r distinct low neighbors:
the five sets of other neighbors per incident high cannot
overlap because the high pairs share only this one low.
Degree fifteen implies r≤2. The mark's six low neighbors
can give at most six mixed triangles using a second high,
contrary to the necessary ten. This excludes the last
ordinary type.

## The 180-high case

Write g_i for Gram vectors of G=18I−L, and u=(sum_i g_i)/18.
Then every g_i has inner product one with u, and ||u||²=216/18=12.
The high components have mutually orthogonal spans. In each exceptional
component let z be the orthogonal projection of u onto its span. It
is a dual-lattice vector, since all selected roots have product one
with it and generate the indicated root lattice. The sum of the
squared norms of these center vectors is at most twelve.

A component of rank r has at most r(r+1)/2 vertices: the
symmetric matrices g_i g_iᵀ have Gram matrix 4I+A_H, which
is positive definite since 2I+A_H is positive semidefinite.
An E6 component has high degree at most ten, by pairing the
twenty neighbor roots into ten opposite pairs. Here high degree
is at least ten, so all its roots have product twelve with
their aggregate. For cardinality N the aggregate has squared
norm 12N, and its product with z is N. Thus N≤12||z||².

For E8 the nonzero squared norms of z are even. If ||z||²≥4,
N≤36≤14||z||². If ||z||²=2, the root slice at product one
with z splits into 28 opposite pairs and at most one of each
pair can occur, again giving N≤14||z||².

For E7, if ||z||²≥2, N≤28≤14||z||². Below two the exact
dominant dual-lattice enumeration finds just one nonzero center
direction, of norm squared 3/2. Its product-one slice has
27 roots and is 16-regular for adjacency at root product one.
To have N≥23 one deletes at most four roots. Every remaining
degree must be even, so every remaining root must lose an even
number of neighbors. For each deletion the code checks this
and the local high-triangle constraint. All possibilities
are rejected except 45 deletions of three roots, yielding
24 highs, each with 14 high neighbors and 60 triangles
among those high neighbors. The ledger counts all these
deletions, not just orbit representatives.

For each such 24-root subset the aggregate s equals 16z, as
checked in root coordinates. A low projection p lies in the E7
dual lattice and has norm squared at most three. If it touches
the component, the positive number of high incidences is
p·s=16(p·z), a multiple of eight, since the E7 Cartan inverse
has denominator two. The total degree is fifteen, hence the
number is exactly eight. Every high needs two lows, so exactly
six distinct lows must touch the component. The low-low codegree
cap (both edge and nonedge) is six, hence no two such lows
can have the same eight-high mask.

The code obtains every dual-lattice vector of squared norm at
most three by first enumerating dominant simple-root products,
then taking the finite closure under the simple reflections.
For each deletion, it keeps valid masks of size eight whose
selected high vertices have degree at least four within the mask.
Indeed the mixed triangle count at each high must be 72−60=12.
From its two lows, at most one of these triangles is a low-low
edge and the other low can contribute at most seven common highs.
Thus each of these mixed edges needs at least four common highs.
This leaves at most three masks per deletion, fewer than the six
required. Therefore E7 with squared center norm 3/2 has N≤22.

In every allowed component we consequently have N≤(44/3)||z||².
Sum over the mutually orthogonal high components: at most
(44/3)·12=176 highs can occur. This contradicts 180.
