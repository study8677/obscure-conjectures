# A stronger short-dual bound for the remaining order-192 spectrum

For degree 21/22, any dual vector of squared norm less than 14/15
gives a 4-eigenvector taking only values −1, 0, 1 on the vertices.
This strengthens the [7/10 bound](../2026-12-05-order-192-degree21-rank4-final)
and applies to the remaining multiplicity-five spectrum. It is
not an exclusion of that spectrum. Run `python3 scripts/replay.py`
for the [exact arithmetic certificate](certificates/bounds.json).

As before, the integral eigenvector (phi) has zero sum and
(sum_iphi_i^2=240|w|^2<224). The stated norm bound
and squared row norms 4 and 8 imply entries of magnitude at
most two, and only high rows can attain magnitude two.
An extreme sign class induces minimum degree 14 and is the
line graph of a bipartite edge subgraph of maximum base
degree 14. Each nonempty class therefore has at least
(a(16-a)ge28) vertices as in the preceding proof.
Both signs would already contribute 224. If only one sign
occurs, take it to be +2 and let m be its class size. The
zero sum gives a second moment of at least 6m, so (28≤m≤37).

In the extreme class's bipartite edge subgraph, every incident
base vertex of degree a must have (a(16-a)≤m). Thus its
degree is 2 or 14. Two degree-14 vertices cannot be adjacent:
one would then have 14 neighbors whose degree sum is at
least (14+13·2=40>m). A degree-two vertex can only meet
degree-14 vertices. Every nonempty component thus has at
least 28 edges, and if there were three degree-14 vertices
in it there would be at least 42 edges. Consequently the
whole extreme subgraph is exactly (K_{2,14}), with 28 edges.

Every vertex of its line graph has exactly 14 neighbors
of value 2. The other eight neighbors all have value 1, since
the sum of their deficits from 2 is eight. This supplies
224 edges between the extreme class and value-1 vertices.
Each high value-1 vertex sees at most two extremes: the
two degree-14 base hubs are saturated in the full base, so a
new edge can touch only an outer vertex (at most one, as
they lie on one side).

For a low value-1 vertex let t be its number of extreme
neighbors. Its neighbor sum is 17 by the 4-eigenvector
equation, and all entries outside the extreme class are at
least −1. Hence (3t−21≤17), so (t≤12).
The low row projected onto the span of the (K_{2,14})
edge rows has 0/1 inner products with them. In base
coordinates these are sums across a complete bipartite
graph. If the coordinates vary on one side the other
side must be constant: two different values on the
first side, after adding a coordinate from the other
side, must always give 0 and 1. After shifting by the
bipartition-sign null vector, the projection is therefore
represented by selecting a subset of only one side.
A selected hub would give at least 14 extreme neighbors,
so only outer vertices can be selected. Selecting k of
them gives (t=2k≤12) and projected squared norm
(k-k^2/16≤3). Thus k≤4 and t≤8.

Every value-1 vertex therefore sees at most eight extremes,
so there are at least 28 such vertices. Their contributions
together with the compensating −1 entries and the extreme
class give second moment at least (6·28+2·28=224),
contradicting the strict upper bound.
