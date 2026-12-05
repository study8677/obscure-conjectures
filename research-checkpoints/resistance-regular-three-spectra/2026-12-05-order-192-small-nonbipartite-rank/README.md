# The degree-21/22 spectra have only order-11 or order-12 nonbipartite bases left

In either remaining order-192 degree-21/22 spectrum, a
nonbipartite ordinary base must have 11 or 12 vertices and at
least one strictly half-integral low projection. This extends
the [large-base rank obstruction](../2026-12-05-order-192-rank-obstruction).
Bipartite bases are not addressed here. Run `python3 scripts/replay.py`
to reproduce the [finite rank certificate](certificates/rank.json).

Each high edge has base endpoint degree sum at least 14 and even
(by the existing low-neighbor bounds), so base order n is at least 8,
every base degree is at least 15−n and all base degrees have uniform
parity. The large-base rank obstruction excludes n≥13. In the range
8≤n≤12, each integral low coordinate is nonnegative because base
degrees are at least three. A strictly half-integral projection has
all entries ±1/2, since any magnitude at least 3/2 would give squared
norm bigger than 3. The number T of such rows must be even:
the full coordinate sum is 12, whereas their contribution is a
half-integer on every coordinate if T is odd.

## No half-integral rows

If T=0 the matrix M=24 times the compression of the 4-eigenspace
projector has diagonal 7, off-diagonal entries −1, 1, or 3, and
entry 1 on all base edges. This follows as in the preceding rank
obstruction: an off-diagonal counts at most two two-position low
selections, and none on base edges. Let c be the maximum of 1/a+1/b
over endpoints of degree sum at least 14, with degrees between
15−n and n−1. There are m≥n/c base edges, by summing the reciprocals
over edges. So tr(M²)/n≤49+9(n−1)−16/c. The exact rank-5 inequality
fails at each n=8,…,12, as the table verifies.

## Order eight or nine

At order 8 the degree bound forces K8. A half-integral row has an
independent negative set, hence at least seven positives, giving
at least 21 high neighbors. A degree-21 vertex can have at most
20 high neighbors (its number of low neighbors is odd). Thus T=0.

At order 9 degrees are six or eight: the only other uniform parity
case would have all degrees seven, impossible on nine vertices.
The degree-six vertices have no base edges among them and are
degree-two in the complement, so they form a triangle if nonempty.
In K9 the half-integral projection violates the same high-degree
bound as at order eight. In K9 minus a triangle, six vertices
are universal and any half-integral row with at least seven
positives has at least 21 high neighbors. The only potentially
valid row has its negatives exactly on the omitted triangle.
It cannot occur twice: its projection has squared norm 9/4 and
residual squared norm 3/4, giving full dot at least 3/2 on any
two copies. Since T must be even, T=0 again.

## Order ten: all base shapes

The script lists 28 shapes up to isomorphism, using the following
exhaustive shape rules.

* Odd degrees without degree five give degrees seven or nine;
  the complement is disjoint cycles of lengths at least three
  and isolated vertices.
* If there is a degree-five vertex, all its neighbors have
  degree nine. There must be exactly five universal vertices.
  On the other five vertices the induced degrees are zero or
  two, with some isolated vertex, so there is no cycle, a
  triangle, or a four-cycle.
* For even degrees the complement degrees are one and three.
  The x vertices of base degree six form a clique in the
  complement (x≤4); each uses its remaining 4−x complement
  neighbors among distinct degree-one vertices. All unused
  degree-one vertices are paired.

## Order ten: exact half-integral rank check

For each shape the script enumerates all half-integral vectors
with independent negative set, at most 20 high neighbors
(edges inside the positive set), and the necessary center bound
(7−P)²≤11, where P is the positive count. Residual squared norms
are 1/2, and their inner products with the residual of w are
(7−P)/2. Two distinct sign vectors at Hamming distance d have
projected dot (5−d)/2. At odd d the inner product is an integer,
so the residuals must be orthogonal; only d=3,5 are possible.
At even d their residual vectors must be equal or antipodal
because the projected dot is half-integral. At d=2 they must
be antipodal, at d=6 equal, and at d=4 either is allowed.
The center pairings must agree with those signs. Copies of a
single sign vector cannot repeat because the full dot would
be at least 2. The script uses the stated pairwise tests as
necessary conditions; it need not establish a joint residual
realization for any inspected set.

For an even nonempty set of half-integral rows, any integral
projection of support three has no residual and pairs
half-integrally with those rows. Hence all integral projections
use at most two positions. The multiplicity of any pair is
in {0,1,2}. A pair at a base edge is impossible, and a pair
of negatives in any selected sign vector is also impossible:
their projected dot would be −1 and residual dot at most
√(1/2), contradicting nonnegative full dot.

The scaled frame compression 2M has diagonal 14−T+4b_i,
where b_i counts the negative signs at position i, using
the fixed row-coordinate sum 12. Its off-diagonal at i,j is
4 times the base adjacency minus 2 plus the sum of sign
products at i,j plus 4 times the integral pair multiplicity.
For each candidate sign set the replay bounds the trace square
by maximizing each permitted off-diagonal square separately.
If the rank-5 trace inequality does not already fail, at most
one integral pair multiplicity remains unspecified; the
script tries every value 0,1,2 and rejects every resulting
matrix by exact rational positive-semidefinite rank elimination.
This removes n=10, leaving only n=11,12.
