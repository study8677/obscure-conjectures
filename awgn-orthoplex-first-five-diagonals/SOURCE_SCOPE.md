# Source interoperability

Original: Nikola Zlatanov, arXiv:2608.25805v1,
https://arxiv.org/html/2608.25805v1 .
Conjecture 1 is in the terminal part of the orthoplex-range discussion:
for integer 3 ≤ k ≤ n−1, K*_{n+k,n} equals 4k(k−1). This draft only
covers n−k in {1,2,3,4,5}. It does not reclassify the remaining open range.
The Gaussian soft-packing energy is equation (27), where its pair
index set is ordered. Theorem 2 and equation (35) identify the limit
of the minimum with K*. Our upper construction is provided
explicitly, with the same asymptotic purpose as Proposition 5 in §VII-B.
The optimal packing correlation is zero in this range, both by the
source's orthoplex bound and the elementary proof in §1. The original
version was verified directly. A narrow open-web search did not
surface a prior proof of the proposed three-diagonal result; that is
not an exhaustive priority search.

## Seven-dimensional addition
The initial three-diagonal theorem above remains unchanged. The separate
seven-dimensional theorem in PROOF_N7_K3.md adds the point
((n,k,M)=(7,3,10)) (one point on the fourth diagonal), not that whole
diagonal. Corollary 2, Eq. (34), gives the quantitative error-to-soft
comparison at fixed finite (M,n) with packing correlation below one.
Theorem 2, Eq. (35), identifies the common limit as (K^*_{M,n}).
Both are in the original, linked version of the paper. Eq. (27) counts
ordered pairs; the scale for this case is (7gamma/4). No source
asymptotic hypothesis is added to the unconditional Lean geometric
bound. The only receiver interface uses the named paper theorem as an
explicit hypothesis. Specific searches for an earlier solution of this
dimension-7 case surfaced the original and secondary summaries, not a
prior proof. That is not an exhaustive priority claim.

## Fourth and fifth diagonals
The uniform geometric squeeze is unconditional on the two entire diagonals,
with `k >= 3`. As in the seven-dimensional case, the exact receiver-error
formulation explicitly takes the paper's published Eq. (34) comparison.
Its scale is `(k+4)*gamma/4` or `(k+5)*gamma/4`, respectively. This is not
a claim to resolve the remaining dimensions of the cited conjecture.
