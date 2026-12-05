# Corrected six-dimensional rank-six enumeration at order 198

This is a **partial** exclusion for the spectrum with degrees 15/16 and
positive Laplacian roots 3, 11, 18 (multiplicities 6, 54, 137). It does not
exclude order 198 or settle the existence question in Khan–Haidar, §8(2).

## Correction and exact scope

The prior six-dimensional extension used a five-entry initializer for
the permutation seed. Its sixth entry defaulted to zero. In the all-high
case the resulting nonpermutations could remove a genuine lexicographic
representative. In the one-low case the old type-preservation test
accepted none of those seeds, so it performed no permutation reduction.
Use this checkpoint rather than the prior rank-six partition counts.
The independent structural restrictions do not use the defective code.

The corrected generator starts from the full identity permutation and
requires 720 type-preserving permutations for an all-high basis or 120
for a one-low basis. It keeps the lexicographic minimum among those
permutations. The first three entries in that order are the first three
off-diagonal products in the first row. They are nondecreasing because
their partner basis vectors have the same type. In the all-high case the
first entry is the smallest pair product in the entire basis, so the
early pruning of subsequent entries below it is valid.

With the [basis existence and determinant bound](../2026-12-05-order-198-rank-six-structure/PROOF.md),
the ledger exhausts all bases of the following two kinds:
* All-high with first product at least 1.
* One-low with first product at least 1, except that the triple
  (1,1,1) is not included.

The exact counts are in `certificates/COUNTS.tsv`. Run `bash replay.sh`
with C++17, zstd and standard shell tools. It regenerates those subpartitions
and checks each capped-projection certificate with the separate integer
checker. The omitted one-low triple and first products -1 and 0 are not
covered by this replay. This checkpoint does not claim Lean formalization.

## Extra restriction for ordinary line components

Use the [line-component reduction](../2026-12-05-order-198-rank-six-middle-pairings/PROOF.md)
to obtain the permitted base pairs. A large degree-11 base vertex gives
11 high edge-vertices. Any pair shares nine high neighbors in that star.
The total common-neighbor count of a high edge is at most nine and reaches
nine only for identical rank-six frame vectors. Thus the whole star has a
single frame vector, and each low vertex can meet at most one edge-vertex
in the star.

For distinct degree-11 stars let r be the number of shared small base
endpoints and r4 the number of these of degree four. Across the 121 pairs
of edge-vertices there are r adjacent pairs, one per shared endpoint.
The sum of high common-neighbor counts is 20r + 2r4: each shared endpoint
provides ten contributions via each center and another two on the
adjacent pair if the shared endpoint has degree four. A high component
outside the line component provides no common high neighbors. Each low
vertex contributes to at most one cross-star pair. If t1 and t2 count
degree-four endpoints in the two stars, this low contribution C is at
most min(55-2t1, 55-2t2), since k is 3 at a degree-four endpoint and 5 at
a degree-two endpoint. If b is the frame product between the stars, the
nonedge codegree b+1 and edge codegree b+4 give
`121(b+1) = 17r + 2r4 + C`. In particular r=0 forces b=-1,
whereas any positive r forces b>=0 and hence 121 <= 17r+55. Thus two
degree-11 stars meet at no small endpoint or at least four.
