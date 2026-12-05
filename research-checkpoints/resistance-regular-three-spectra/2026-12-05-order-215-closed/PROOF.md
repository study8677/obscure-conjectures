# Order 215: too few generalized-line hosts

The [arithmetic roster](../2026-12-05-orders-210-215-arithmetic/README.md)
leaves one candidate at 215: degrees 46 and 48, with 186 highs,
and positive Laplacian eigenvalues 2, 43, 50 of multiplicities
3, 42, 169. Let B=(L−43I)(L−50I)−10J=1968E₂. Its diagonals
are 28 on a high and 24 on a low. The high-high edge, high-high
nonedge, and mixed-edge codegree caps are respectively 41, 38, and
36, by the off-diagonal formula and Cauchy–Schwarz. On a high the
total edge deficit from LB=2B is 56; a mixed edge costs at least
28−floor(sqrt(28·24))=3. Thus each high has k≤18 low neighbors
and at least thirty high neighbors.

The high block of G=50I−L is 2I+A_H. At a marked root an
exceptional component has at most 28 high neighbors: E8 roots
pairing to one with the mark come in 28 opposite pairs, at most
one of each pair being usable. The E6 and E7 bounds are smaller.
Since every high has at least thirty high neighbors, all high
components must be generalized-line.

For a marked high with k low neighbors, the cubic diagonal
identity gives 2T+2k=1912. Summing the mixed-edge codegree cap 36
over its k low neighbors bounds the triangles involving a low by
36k. The number of edges among its high neighbors is therefore
at least T−36k=956−37k.

Consider a marked ordinary base edge. Its endpoint weights
a≤b sum to 50−k. The count of edges among its high neighbors is
at most C(a−1,2)+C(b−1,2)+(a−1), where C(n,2)=n(n−1)/2.
Indeed the two neighbor stars give the first two terms, and cross
edges come only from common ordinary leaves, at most a−1. Opposite
attachments only decrease this upper bound. The arithmetic ledger
checks every k from zero through eighteen and every a≥16:
the upper bound is below 956−37k. Thus no marked ordinary edge
has two endpoint weights at least sixteen. Since a+b≥32, every
ordinary edge has exactly one such endpoint. An attachment host
has weight b=deg_H+2≥32, so it is also at a large host.

All ordinary and attachment highs therefore partition into the
stars of hosts of weight at least sixteen. A host with attachments
has weight at most forty, since its opposite pair is nonadjacent
with b−2 common highs. A host without attachments has weight at
most 43, since two of its ordinary highs are adjacent with at
least b−2 common highs. The high Gram block within each large
host is the clique Gram block with a matching removed, so its
row sum is at least the host weight. The adjacency matrix
between these host blocks consists of disjoint cliques on ordinary
edges sharing a small endpoint, and zeros elsewhere. Its form is
bounded below by minus the identity.

Consequently the high Gram form on the space constant on each
large host is at least fifteen times squared norm. By the
min-max principle and extension by zero to the low vertices,
the number of hosts is at most the number of eigenvalues of G
above seven, namely four (50, and 48 with multiplicity three).
At most four hosts of weight at most 43 cover at most 172 highs,
contrary to the required 186.
