# Exact exclusions at orders 162–164

The corrected integral rosters agree on 21 candidates at
162, none at 163, and one at 164. CASES.tsv matches every
row to a rank-one screen, the signed argument below, or
one of the seven exact Gram ledgers.

For the exceptional simple spectrum at order 162, the degrees
are 23 and 24 and the roots are 3,18,27. The projector numerator
\(B=(L-18I)(L-27I)-3J\) is rank one. Its diagonal is zero at
degree 23 and 3 at degree 24, so its high vectors have squared
norm 3 and signs \(+\) and \(-\), in equal populations. A high
vertex with \(b\) opposite-high neighbors and \(c\) low
neighbors loses \(6b+3c=3\cdot3\) from the maximum possible
neighbor sum, hence \(2b+c=3\).

If two opposite high signs are adjacent, then both have
\(b=1\), \(c=1\). There can be no common high neighbor:
at each sign the only opposite neighbor of one of the
endpoints is the other endpoint itself. There is at most
one common low neighbor. But the off-diagonal projector
formula prescribes \(-3+3+48-45=3\) common neighbors,
a contradiction. Therefore opposite high signs are
nonadjacent and their codegree is \(-3+3=0\).
At a low vertex the eigenvector equation requires equal
numbers of high neighbors of the two signs, so any low
vertex meeting one high sign would have to meet both.
That would give a common neighbor to an opposite pair.
No low–high edges can exist, contradicting connectedness.

For the frame ledgers use the [basis and interpolation
argument](../2026-12-05-integral-audit-through149/PROOF.md).
The permitted basis is high-only for 162A–F and unrestricted
for 162G. In each restricted case the total low trace is
below one frame unit. The bounds are the off-diagonal
codegree bounds, sharpened for 162A/B as follows. Their
low frame is zero. A high vertex has norm squared 8,
degree 25 and root 2; its total deficit 16 forces at
least nine same-profile neighbors. Hence every high
profile has at least ten members. A high–high product
below \(-3\) would force all edges between those types,
which exceeds the same deficit. Therefore the high–high
lower bound is \(-3\). Low rows give exactly zero.

The regenerated basis counts for 162A–G are respectively
1, 29, 2, 2, 2, 5,953 and 93,921. Every generated row
has an exact scalar projection, full-frame or
mandatory-neighborhood certificate. In particular the
singleton-low rank-four case is also excluded by its
complete exact Gram ledger, without invoking a graph
classification. No numerical solver runs during replay.
