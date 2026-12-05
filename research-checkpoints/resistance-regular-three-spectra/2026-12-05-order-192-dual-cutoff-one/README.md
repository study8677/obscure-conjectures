# Short-dual cutoff one for the last order-192 spectrum

For degree 21/22 and the established bipartite-base geometry,
an integral 4-eigenvector furnished by a dual vector of squared
norm strictly less than one has entries in {−1,0,1}.
This strengthens the
[14/15 cutoff](../2026-12-05-order-192-strong-short-dual)
for the last multiplicity-five candidate; it is not a complete
exclusion. Run `python3 scripts/replay.py` for the
[arithmetic certificate](certificates/bounds.json).

The zero-sum eigenvector has second moment less than 240.
Its entries have magnitude at most two, and only high
vertices can attain two, because the dual norm squared is
strictly less than one and low rows have squared norm four.
Each extreme sign class is a bipartite-base line graph of
minimum degree 14 and thus has at least 28 vertices.

## Structure of any extreme class with at most 39 vertices

As before, an incident base vertex of degree a requires at
least a(16−a) edges; thus the only degrees possible in this
range are 2,3,13,14. Call degrees 13 and 14 large.
There cannot be an edge between two large vertices. If the
component containing that edge had only one large vertex on
one side, the opposite side could contain no small vertex
(those need at least two large neighbors). Its large endpoint
would have at least 13 neighbors all of degree at least 13,
which already exceeds 39 edges. Otherwise each side has two
or three large vertices, with counts x,y (four would exceed
39 edges). Their total incident edges are at least
13(x+y)−xy≥48, again impossible.

Hence every component has all hubs on one side and all
small vertices on the other. It must have two or three hubs;
two hubs force (K_{2,14}), and three hubs need at least
39 edges, with equality forcing (K_{3,13}). There can
only be one nonempty component, since each requires at
least 28 edges. Therefore the only extreme classes in this
range are the line graphs of (K_{2,14}) and (K_{3,13}).
In either case their internal degree is exactly 14, so
each extreme vertex has eight outside neighbors with
the corresponding value of magnitude one.

## Both extreme signs and the single class of size 39

If both signs occur, their total cardinality is at most 59
by the second moment and each is at least 28, so each is
(K_{2,14}) in its base. A value-1 vertex of degree d with
t neighbors of value 2 satisfies (4t-2d≤d-4), since every
other neighbor has value at least −2. Thus (t≤15).
The same holds for the opposite sign. Each sign supplies
224 edges to its magnitude-one class, so there must be at
least 15 magnitude-one vertices of each sign. The second
moment is then at least 254, contradiction.

With one extreme sign, use the positive sign without loss.
The zero sum gives second moment at least six times the
extreme count, so it is at most 39. If its count is 39,
the 312 edges to value-1 vertices require at least 24
of those vertices: now other values are ≥−1, giving
(3t-d≤d-4) and (t≤13) for degree at most 22.
The second moment would be at least 282.

## Single (K_{2,14}) class

A high value-1 vertex sees at most two extremes, and a
low value-1 vertex adjacent to extremes selects k≤4
outer positions of the complete base, as proved for the
preceding cutoff. Suppose any such low row selects four.
Its projection onto the extreme component has squared
norm (4-16/16=3), exhausting its norm budget. Hence its
full dot with any other row is determined by their
projections onto this span. A low row selecting k outer
positions pairs with this row by the overlap count minus
(k/4), which is not integral for (k=1,2,3). A high row
adjacent to the extremes must use one outer coordinate
and a coordinate outside (K_{2,14}) (the hubs are
saturated). Its pairing with the full-norm row is the
indicator of that outer position minus (1/4), also
not integral. Thus the only rows seeing extremes outside
their class are also low rows selecting four positions.

There are exactly 28 such low rows, because each sees
eight extreme edges and the total incidence count is
224. Each outer position is selected eight times. Two
distinct selected four-sets have intersection one or
two, since their full dot is the intersection size
minus one. For a fixed four-set the sum of its overlaps
with the other 27 is (4(8-1)=28), so it has exactly one
low neighbor in these 28 rows. Rows with no extreme
neighbors project to zero and contribute no further
neighbors to a full-norm row. Its degree would be
eight plus one, not 21. So no four-set row is possible.

Without four-set rows, a magnitude-one vertex sees at
most six extremes. The 224 edges thus need at least 38
value-one vertices, forcing second moment at least
(6·28+2·38=244), again a contradiction.

## Conditional extension to 61/60

The same proof works for squared norm below 61/60 provided
no low row can attain ±2 in the chosen direction (for example,
when the available low profiles all evaluate to −1, 0 or 1).
The second moment is now strictly below 244, and the norm
bound still caps all evaluations at two. With both signs, each
extreme count is at most 32, so the same two-class contradiction
applies. With one sign its size is at most 40. The same degree
and incidence bounds in the base apply through size 40.
A size-40 class would need three hubs of degrees 13,13,14.
A small degree-two vertex would need two degree-14 neighbors,
so all small vertices would have degree three, making the
edge count divisible by three. Thus size 40 is impossible.
The remaining two single-sign cases have second-moment lower
bounds 282 and 244, or the degree contradiction in the four-set
case, as above.
