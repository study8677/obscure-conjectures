# Degree 21/22 at order 192: restrict exceptional components and low neighbors

This is a partial result for roots 4, 16, 24, degree classes 21 and 22,
and multiplicity at 4 equal to four or five (48 or 108 high vertices).
Any full E8 component of the high-induced subgraph must have center
squared norm 2. Every vertex of that component has at least two
degree-21 neighbors. The only other exceptional case is E7 with center
squared norm 3/2. In fact every degree-22 vertex has at least two
low neighbors, regardless of component type. This does not exclude
either spectrum.

Run `bash replay.sh` with Python 3 and a C++17 compiler. It recomputes
the dominant root slices, cross-checks the [maximal compatible subsets
and 12-core fixture](certificates/core.txt), checks the norm-six
projection constraints, checks all eligible E6/E7 slices and checks
the norm-two neighborhood bound.

## Frame premises

Let H=24I−L, with Gram rows h_i, and w=(Σh_i)/24. It has nonzero
frame eigenvalues 8, 20 and 24. Low rows have squared norm 3 and
high rows have squared norm 2, with (w,h_i)=1 and ||w||²=8.
The diagonal cubic identity L³−44L²+544L−1536I+8J=0 gives
2t=276−l at a degree-22 vertex, where l is its number of low
neighbors. So l is even. For B=L²−40L+384I−2J, the low and high
row squared lengths are 4 and 8. The high row's neighbor deficits
from 8 sum to 4·8=32, and any low neighbor costs at least 3 by
integer Cauchy–Schwarz, so l≤10. Every high-induced component
has internal minimum degree 12.

A full E8 component means the high rows of the component generate
the E8 root lattice; its center c is the projection of w to their
span and pairs to one with those rows. Integrality and unimodularity
put c in E8, an even lattice. If the component has m high rows,
the two Gram traces give 4m²≤8·26m (diagonal 2, maximum internal
degree 22), so m≤52. Each component's center norm squared is at
least its row count divided by 24 and their spans are orthogonal.
Consequently this center has norm squared at most
8−(48−52)/24=49/6 in the multiplicity-four case, and at most
8−(108−52)/24=17/3 in the multiplicity-five case.
The only candidate squared norms are therefore 2, 4, 6, 8.

## Dominant-center and core checks

Move c to the dominant chamber. Its nonnegative integer simple-root
pairings are at most four because their squares are at most 2||c||².
The inverse simple-root matrix gives the squared norm exactly. The
script regenerates all 240 roots using simple reflections and finds
five possible dominant centers, including one of norm 8 with empty
slice at pairing one. The C++ check enumerates maximal compatible
subsets of each nonempty norm-4, norm-6 or norm-8 slice. Compatibility
means mutual dot zero or one, and adjacency means dot one.
The 12-core of each maximal subset is computed by iterative removal
of all vertices with fewer than 12 surviving neighbors. Every
compatible subset with induced minimum degree 12 lies in one of
these cores, since it extends to a maximal compatible subset and
no core-removal step can remove a vertex of such a subset.

The nonempty norm-8 slice and the norm-4 slice have no nonempty
12-cores. The single norm-6 slice has exactly two possible nonempty
cores, both of size 27. The actual high component need only be a
subset of one of these cores, not necessarily the entire core.

## Excluding norm six for every subset of either core

Suppose the selected high subset has size k≥13. Any low projection
in its span is zero or an E8 root, by integer pairings with the full
generated lattice, unimodularity and squared norm at most three.
For a root projection r the remaining low-row squared norm is 1.
When ||c||²=6, the remaining center squared norm is 2. Hence
|1−(c,r)|≤√2, and only (c,r)=0,1,2 can occur. The zero projection
also contributes zero.

The fixture replay examines all roots at pairing 1 or 2 with c.
On either 27-row core, a root of either pairing is compatible
(dot 0 or 1) with precisely 26 rows for exactly one root per
missing index, or else the compatible part of the core itself
has empty 12-core. Therefore any positive low projection
requires omitting its associated index, and there is at most one
projection of weight 1 and one of weight 2 per omitted index.
No projection r can occur more than twice: equal projections
contribute 2 to the dot, forcing the remaining unit vectors
of any two copies to be antipodes (a full low-low dot lies in
{0,1}). The total low center weight is thus at most 6(27−k).
But (c,Σh_i)=24||c||²=144, of which the selected high rows
contribute k and all other high rows zero. Thus
144−k≤6(27−k), contradicting k≥13.

## Norm two: no vertex with zero low neighbors

By root transitivity normalize c to e_1+e_2. Each root in its
56-root slice has exactly 27 adjacent roots there. The script
checks that their graph is 16-regular and its complement has
exactly one common neighbor for each adjacent pair. If a high
row had l=0, its 22 high neighbors would occupy 22 of these 27
positions. The omitted five vertices have at least three
edges in the 16-regular graph: if at most two edges were
present their complement would contain a K4 with at most one
edge missing, violating the common-neighbor property. The
22 neighbors therefore induce at least 27·16/2−5·16+3=139
edges. This would give at least 139 triangles through the
original vertex, whereas the diagonal cubic gives exactly 138.
Since l is even, l≥2.

## E6, E7 and the ordinary cases

The same trace estimate holds in rank r, so m≤floor(26r/4).
For E6 and E7 the center norm squared is at most
6+floor(26r/4)/24, which is less than 8; using the larger slack
6 covers both multiplicities. Dominant simple-root pairings are
nonnegative integers at most three. The [E6/E7 core fixture](certificates/e67-core.txt)
replays every slice with even a single vertex of slice-degree at
least 12. It leaves only the E7 norm-3/2 case, with slice-degree
16, so its high vertices have at least six low neighbors.

In a generalized line-graph component, a cocktail attachment
would have a unit difference direction across a twin pair,
giving high-row frame energy 2. At most 20 low rows can pair
nontrivially with this direction (each twin has at most 10 low
neighbors), at absolute pairing 1/2. Energy at most 7
contradicts the minimum 8. Thus only ordinary line-graph bases
need consideration outside the exceptional cases.

For an ordinary line-graph base edge uv, l=0 requires base
endpoint degrees a+b=24 and all 138 triangles through the high
vertex to be high-only. In a bipartite base the integer
two-star counts C(a−1,2)+C(b−1,2) at this sum never equal 138.
For a nonbipartite base on at most 12 vertices the endpoint
sum cannot reach 24. At order ≥13 the low projections in the
ordinary e_u+e_v coordinates must be integral: integer edge
sums and an odd cycle make all coordinates integral or all
strictly half-integral, and the latter would cost more than
the squared norm bound 3. At any base vertex of degree at
least four no low projection can be negative there, since
all its neighbors would then need positive integer entries.
The coordinate of the sum of all high and low rows is 12
throughout a connected nonbipartite base (each edge's sum
is 24). Thus every base degree is at most 12. The putative
endpoints both have degree 12, supplying at most
C(11,2)+C(11,2)+11=121 high-only triangles, also impossible.
This excludes zero low neighbors in all ordinary cases.
