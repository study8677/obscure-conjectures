# Exclusion of the order-198 degree-28/31 rank-four spectrum

The spectrum is \(0^1,3^4,24^{29},33^{164}\), with six
low vertices of degree 28 and 192 high of degree 31.
The frame
\[
 B=(L-24I)(L-33I)-4J=630E_3
\]
has squared norms 4 and 13. Its off-diagonal codegree
identity gives
\[
 |N(u)\cap N(v)|=B_{uv}+4+(d_u+d_v-57)A_{uv}.
\]
In particular a product below \(-4\) forces adjacency,
and a nonedge of product \(-4\) has no common neighbor.

## Sharpened Gram minima

At a high vertex, with \(k\) low neighbors and \(t\)
same-profile neighbors, the deficit relative to its
norm 13 is exactly \(3\cdot13=39\). A distinct high
neighbor has product at most 12, and a mixed neighbor
has product at most 7. Thus the basic deficit is
at least \(31+5k-t\).

For a product below \(-4\) between two high types,
each cross-type edge costs at least 18, at least
17 above its basic charge. This forces
\(t\ge9+5k\) and hence both populations at least ten.
All cross-type edges taken together exceed budget 39.
For a mixed product below \(-4\), the forced mixed
edge adds at least 12 to its basic charge, so
\(t\ge4+5k\ge9\). The low endpoint has at least ten
forced neighbors of loss at least 9 each. The other
18 edges could save at most 3 each, leaving
deficit at least 36 above its budget 12. Thus mixed
and high–high dots are at least \(-4\). Low–low
dots have the same floor by their norm bound.

For completeness, equality \(-4\) also forbids an
edge with a high endpoint. A high–high such edge
would add 16 to the basic deficit and give at
least eight same-type neighbors of its endpoint.
The other endpoint has to join all eight, since a
dot-\(-4\) nonedge has no common neighbor, so
would pay at least \(9\cdot17>39\). A mixed such
edge adds 11 to the basic deficit, with \(k\ge1\),
again giving at least eight same-type neighbors.
At the low endpoint the nine forced edges cost
at least \(9\cdot8-19\cdot3=15>12\). The basis
replay only needs the product floor, not this edge
restriction.

## Exact basis certificates

The low trace is \(6\cdot4=24<630\), so choose a
maximum-volume all-high basis of rank four. The
[Gram determinant-sum argument](../2026-12-05-integral-audit-through149/PROOF.md)
gives an integer cutoff of 2762, and the same
proof justifies the square-class and replacement
constraints. The generator exhausts all integral
profiles subject to the \(-4\) floors and these
necessary conditions. Exactly 20,355 bases result.
The integer checker verifies 20,354 scalar
projection certificates and one frame Farkas
certificate with complete sequential coverage.
