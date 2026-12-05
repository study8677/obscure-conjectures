# Exceptional-component exclusion at the ten-neighbor boundary

The rank-six order-204 spectrum has degrees 21 and 22 and positive
Laplacian eigenvalues 3, 17 and 24. For the Gram matrix G = 24I−L,
high/low squared norms are 2/3 and distinct vertices pair to
their adjacency bit. The
[preceding checkpoint](../2026-12-05-order-204-rank-six-k10-reductions/PROOF.md)
gives the local triangle/codegree bounds and excludes all exceptional
cases other than the norm-two E8 slice. The complete exact replay
here includes all seven cases.

For a marked root u with ten low neighbors, choose its twelve high
neighbors from the slice roots pairing to 1 with u. Reject any negative
high pairing. The generator enumerates the Weyl-orbit representatives
of the marked roots using the stabilizer of the dominant slice vector.
The subset checker reduces the twelve-element sets by the reflections
in the root subsystem orthogonal to both u and the slice vector.
Each such reflection also permutes the dual-lattice low projections;
the adjacency and forbidden-pair masks transform accordingly.

In the norm-two E8 case the candidate universe for the twelve high
neighbors has size 27. A marked low projects to the E8 dual lattice,
which equals E8. Its squared projection norm is positive (it pairs
to 1 with u), even and at most 3; it must be 2. Its residual is a
unit vector. Residual dot products between distinct marked lows are
integers (both the total pairing and the E8 projection pairing are
integers). Therefore they are 0, +1 or -1, and by equality in
Cauchy–Schwarz nonorthogonal residuals agree up to sign. The enumeration
of groups of equal residual directions, with signs up to the first
representative's choice, is exhaustive. The code enumerates multisets
of projected lows from the dual-lattice list, and, for each low as it
is appended, every existing signed residual group and one new group.
For the other cases it tests integral-scaled Schur complements.

The residual choices fix the low edges. For high-neighborhood edge
count e, sum c of low mask sizes, and low-neighborhood edge count l,
the marked triangle identity is e+c+l=145. Every mixed edge has at
most 12 common neighbors, so summing over the ten marked lows gives
c+2l<=120. The high-edge cap bounds the remaining occurrences of
each high in low masks. Thus a bound c_max on attainable c must
satisfy 2e+120+c_max>=290. Partial codegree inequalities only count
already fixed common neighbors; final high-pair checks count the
marked vertex, all selected common highs, and all selected common lows.

The certificate columns are type, slice-vector squared norm, marked
root orbit size, eligible high-neighbor roots, surviving high-subset
orbits before low checks, orbits entering low recursion, maximum
low candidate list size, and count of feasible subsets with orbit
weights. For norm-two E8 the relevant row is
`E8 2 56 27 641 641 32 0`. Both the unsplit replay and disjoint
12-way replay produce zero. This is a finite exclusion certificate,
not a Lean proof of the global conjecture.

## No pure cocktail-party component on fourteen highs

A generalized-line attachment with twelve high neighbors has host
weight fourteen, since an attachment sees every host incidence except
itself and its opposite. Every ordinary base edge has sum of endpoint
weights at most fourteen, so there can be no ordinary edge at this
host. This gives exactly seven opposite pairs of high vertices.
Their vectors may be represented as (e_0pm e_j) for (1le jle7)
in an orthonormal eight-coordinate space.

An opposite pair is a high nonedge with twelve common high neighbors.
The high nonedge codegree cap of twelve forces the low neighborhoods
of the pair to be disjoint. Both have size ten. For any low touching
one pair the sum of its dot products with that pair is 1, and this is
the same for all pairs (each pair sums to (2e_0)). Thus the same
twenty lows meet the component, each choosing exactly one vertex
from each pair; in every pair ten choose each sign. The projection
of such a low has (e_0)-coordinate (1/2) and each (e_j)-coordinate
(pm1/2). Its squared norm is 2, so the remaining vector has norm 1.

Two such low sign words at Hamming distance (d) have projection dot
product (7/2-d). Because residual dot products are between -1 and
1, and the total dot product is 0 or 1, the distance must be 2, 3
or 4. At distance 2 the low edge is forced; at distance 4 it is
forbidden. For any of the twenty words the sum of its distances to
the nineteen others is exactly (7cdot10=70) by column balance.
Consequently (2n_2+n_3=19cdot4-70=6), where (n_i) counts the
other words at distance (i). Every word has at most six words
of the opposite parity. If both parity classes were nonempty,
each would have size at most six, contradicting twenty words.
All words therefore have the same parity and each has exactly
three distance-two neighbors, so the induced graph on these twenty
lows has degree three.

Now choose any high vertex in the component. Its twelve high neighbors
form a cocktail-party graph with six opposite pairs, so they contribute
60 triangles. Each of the ten marked lows touches six of the twelve,
so there are 60 further triangles with one high and one low neighbor.
The triangle count 145 requires 25 edges among its ten low neighbors,
whereas degree three on the twenty bounds this count by 15. This is
impossible. The elementary integer consequences are independently
replayed in `scripts/cocktail.py`.
