# A squared-norm-7/2 E7 component and one ordinary odd profile

For the order-325 degree 36/37 row, a rank-seven E7 component
with common projection P of squared norm 7/2 can only have
13 highs. Its fractional middle trace is at least 739/250.
This is a necessary condition, not a realization claim.
Separately, no ordinary odd 3-by-11 base can have 19 edges.

## The E7 section is a triple model

Use the same simple-root Gram matrix A and B=2A⁻¹ as in the
[norm-two section](../2026-12-07-order-325-e7-norm-two-size-census/PROOF.md)
and the [parity and degree conditions](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md).
The simple-root evaluations w of P are integral and have
absolute value at most sqrt(7)<3 by Cauchy–Schwarz. Enumerate
w in [-2,2]⁷ with wᵀBw=7. Reflections in the simple roots close
the orbit of the least such w; the checker verifies it contains
all 576 possibilities. We may fix this representative.

There are 35 roots in its unit-pairing section. A fixed labeling
by the triples of a seven-element set is given in the checker;
it verifies all Gram entries are intersection size minus one.
Thus a valid high selection is an intersecting family of
triples; edges of its high graph join triples that share two
elements. The script computes the independence number of the
disjointness graph, exactly 15. Specifically, for a remaining
set U and vertex i the recurrence takes the greater of the
bounds after omitting i and after taking i and deleting its
neighbors (with one added). These are disjoint exhaustive
possibilities and each reduces the set. An isolated i can
always be taken.

For each size 7 to 15, the exact replay uses the same
include/exclude tree to enumerate all independent sets of the
specified size. A branch is pruned only when its remaining
independence number is below the number still needed. Induced
degree must be even and at least six. A rank check uses exact
Gaussian elimination on the Gram matrices; greedy extension
retains a basis since a rejected vector is in the span already.
The census is:

| Size | Independent sets | Degree-compatible sets by rank |
|---|---:|---|
| 7 | 300,855 | none |
| 8 | 317,730 | none |
| 9 | 221,865 | none |
| 10 | 100,296 | 63 of rank 5 |
| 11 | 29,295 | none |
| 12 | 5,950 | 245 of rank 6 |
| 13 | 910 | 35 of rank 7 |
| 14 | 105 | none |
| 15 | 7 | 7 of rank 6 |

Smaller sets cannot span rank seven and larger sets are ruled
out by independence. For each rank-seven choice, the 128
assignments of bits on its basis determine every possible low
projection y. Write q=||y||² and s=y·P. The checker proves
every assignment with q≤3 and q<s fails to pair to a bit with
at least one retained root. Hence sum q≥sum s=39·(7/2)−13
by the graph-vector identity. Add the high trace 26, subtract
the baseline 63 and the common correction
30·39·(7/2)/325=63/5, then divide by 25. The result is 739/250.

## Odd 3-by-11 with 19 edges

Such a base would have four degree-three leaves and seven
degree-one leaves. All four degree-three leaves meet all
three hubs. The hub degrees are odd, so each hub needs a
positive odd number of private degree-one leaves. Each such
edge requires hub degree at least seven from the minimum
line-graph degree six. Thus each hub needs at least three
private leaves, for at least nine in total rather than seven.
The six labeled positive-odd allocations of seven private
leaves can also be replayed directly.
