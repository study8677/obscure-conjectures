# Degree 21/22: nonbipartite base order 11 is excluded

In both remaining order-192 degree-21/22 spectra, an ordinary
nonbipartite base can now only have order 12. The
[previous rank check](../2026-12-05-order-192-small-nonbipartite-rank)
excluded all other orders except 11. The two spectra remain open;
this does not restrict their bipartite bases. Replay with
`python3 scripts/replay.py`; [exact totals](certificates/rank.json).

## Exhaustion of the base graphs up to isomorphism

At order 11, uniform degree parity and handshaking force even
degrees, so they are 4, 6, 8 or 10. A degree-4 vertex only has
degree-10 neighbors (endpoint degree sums are at least 14).
There must be exactly four universal vertices, and the graph
on the other seven has degree in {0,2,4}, with at least one
isolated vertex. Vertices of residual degree two cannot be
adjacent as their original degrees both equal six. Fix one
isolated vertex and enumerate every graph on the other six.

Without degree four, the complement has degrees 4, 2, 0.
Its x degree-four vertices are a clique because two base
degree-six vertices cannot be adjacent, so x≤5.
Each complement degree-two vertex chooses a subset of at most
two of those clique vertices as neighbors. It suffices to
enumerate a multiset of those subsets because these outside
vertices can be relabeled; each central vertex needs 5−x such
neighbors. After their removal, the outside graph consists
of isolated vertices, paths pairing up all residual degree-one
vertices, and cycles. For every pairing, allocate an arbitrary
number of residual degree-two vertices to each path and partition
the rest into cycles of lengths at least three. Residual
degree-two vertices have no neighbors among the central clique,
so their labels have no effect on this step. Together with any
isolates from the original complement this covers every base.
The 1,330 enumerated representations need not all be distinct
up to isomorphism.

## Rank obstruction

The earlier check shows that at least one strictly half-integral
low projection is necessary, with an even total number T.
At order 11 such a row has all coordinates ±1/2 and residual
squared norm 1/4. A sign vector with P positives must have an
independent negative set, no more than 20 edges among its
positives, and (15−2P)²≤21 by applying Cauchy–Schwarz to its
residual inner product (15−2P)/4 with the residual of w.
Distinct copies of the same half-projection are impossible.
For two different sign vectors at Hamming distance d the
projected dot is (11−2d)/4. The full dot is 0 or 1 and the
residual dot has absolute value at most 1/4; hence it must
be ±1/4 and the residuals are equal or antipodal. Their
nonzero center pairings force the relative sign. The script
uses this exact pair condition and enumerates every nonempty
even set of compatible sign vectors.

As in the order-10 proof, all integral projections have support
at most two if a half projection occurs. A pair cannot occur
at a base edge or where a selected half projection has two
negatives, and otherwise occurs at most twice. For the
scaled frame compression 2M this gives diagonal 14−T+4b_i
(b_i counts negatives at position i) and off-diagonal
4 times adjacency minus 2 plus the sum of sign products and
4 times the integral pair multiplicity. Maximizing the entry
squares separately gives an exact upper bound on tr((2M)²).
Every enumerated half set violates the necessary rank-5
inequality, or has a negative diagonal. Thus order 11
cannot occur in either remaining spectrum.
