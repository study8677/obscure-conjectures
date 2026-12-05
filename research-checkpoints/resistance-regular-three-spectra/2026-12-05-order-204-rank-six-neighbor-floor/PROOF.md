# No high vertex has fewer than six low neighbors

Assume degrees 21 (low) and 22 (high) with the Laplacian spectrum
in the README. Let \(k\) count a high vertex's low neighbors.
From the same [cubic and Gram calculations](../2026-12-05-order-204-rank-five/PROOF.md)
as for the rank-five spectrum at this order, \(k\) is even,
the vertex has \(T=150-k/2\) triangles, and high-edge,
high-nonedge and mixed-edge codegrees are at most 15, 12 and
12, respectively. Thus \(k\le14\), since \(2T\le15(22-k)+12k\).
For two lows the codegree is at most \(9+\delta\), with
\(\delta\) their adjacency indicator. In particular \(H\), the
high induced graph, has minimum degree at least eight and Gram
matrix \(2I+A_H\) inside \(G=24I-L\).

## Generalized line components

Weights of base endpoints sum to \(24-k\) and have the same
parity. An attachment host has weight at most 14 by its opposite
pair's high nonedge codegree, so an attachment vertex has degree
at most 12 in \(H\). A larger base weight has no attachments;
it cannot reach 18 because two edges at that base vertex would
share at least 16 high neighbors. For a base edge with weights
\(a\le b\), the upper bound on internal triangles is
\(\binom{a-1}{2}+\binom{b-1}{2}+a-1\): the two stars give
the binomial terms and crossing triangles use common base
neighbors. Internal triangles number at least \(T-12k\).
Exact arithmetic leaves no pair for \(k=0\), only 5/17 for
\(k=2\), and the three pairs 3/17, 4/16, and 5/15 for \(k=4\).

At weight 17 the 17 base-edge vertices share at least 15
high neighbors pairwise, so no pair shares a low. For 5/17
with \(k=2\), each low neighbor of the marked vertex sees
at most four other high neighbors of that vertex, at the
small endpoint, and at most one of its low neighbors. The
mixed triangle count is therefore at most 10, but at least
\(149-130=19\) would be needed.

With \(k=4\), count triangles using a low by counting high-low
wedges across the two endpoint stars and adding the edges among
the four low neighbors (at most six). For weights 3/17 the
large star contributes zero, the small star at most eight,
giving at most 14 instead of the required 25. At weights
4/16 a pair in the large star can have at most one common low
(they share at least 14 highs), giving at most \(15+12+6=33\)
mixed triangles instead of the required 37.

For weights 5/15, every common base neighbor \(w\) of the
endpoints must itself have weight five: all base edges have
weight sum at most 20 now that \(k=0,2\) are ruled out in
these components, and the edge from \(w\) to the small endpoint
has weight sum at least ten by the minimum degree eight in
\(H\). That latter edge-vertex has \(k=14\). Its edge codegree
sum is 286 while the sum of edge upper bounds is 288, so each
of its high edges has codegree at least 13. Yet its edge to
the marked vertex shares only three high neighbors at the
small endpoint and at most one high neighbor across the
stars, and at most the marked vertex's four low neighbors.
This contradicts 13. Accordingly the marked pair has no
common base neighbor, so its internal triangle count is at
most 97. The stars contribute at most \(14\cdot2+4\cdot4\)
to mixed triangles (large-star pairs share at least 13 highs),
and the low edges at most six. That total of 50 is below
\(148-97=51\), proving the claim.

## Exceptional components

The vector \(t=\sum_i u_i/24\) of the \(G\)-frame has squared
norm \(17/2\) and pairs to one with every vertex. The same
dual-weight and slice method as in the
[root-one paired-low proof](../2026-12-05-order-204-root-one-equitable/PROOF.md)
lists all eligible exceptional components and marked root orbits.
For \(k=0\), the marked neighborhood needs 22 roots and
150 induced edges with the high codegree bounds. For \(k=2\),
it needs 20 roots and 149 total triangles; the exact paired
low mask test includes norm and residual inner-product bounds.
Both are impossible. For \(k=4\), enumerate 18 selected high
neighbors; their induced edges are between 100 and 148, and
the per-high codegree cap is 15. Counting codegree deficits
at the marked vertex gives the cheap necessary bound
\(\sum_{j}\max(0,11-d_S(j))\le22\), since four mixed edges
use at least eight of the total budget 30 and at most four
low neighbors can contribute to a codegree with a high.
Only the norm-two E8 orbit has any eligible sets, 59,040.

All projected low vectors in that E8 component are either zero
or roots of squared norm two, because its dual lattice is itself
and the low \(G\)-norm squared is three. Pairing to one with the
marked root excludes zero. For each eligible high neighborhood the
checker enumerates all compatible four-tuples of these roots (with
repetition allowed) and every low adjacency pattern. It imposes
the total triangle and edge codegree bounds using high and low
common neighbors. The orthogonal residual vectors have squared
norm one, and their pair products are integers, namely each
chosen adjacency minus the integral projected product. A product
of magnitude one forces equality up to sign, giving the
transitive residual Gram check. This necessary test and the
codegree bounds find no eligible tuple. Therefore \(k=0,2,4\)
are impossible in every component, proving the stated floor.
