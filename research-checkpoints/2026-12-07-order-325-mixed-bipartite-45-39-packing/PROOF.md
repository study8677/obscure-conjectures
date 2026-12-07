# Incompatible 45-high and 39-high bipartite components in 36/37

In the order-325 degree-36/37 row, the complete K5,9 base and
the odd 3-by-37 base with 39 edges cannot coexist. Their 45
and 39 edges would account for all 84 high vertices.
This rules out one packing, not the complete spectral row.

Use the [order-325 parity, triangle and frame identities](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md)
and the [odd site cap of thirteen](../2026-12-07-order-325-odd-hubs-cap13/PROOF.md).
The odd 3-by-37 base has one degree-three leaf and 36 leaves of
degree one, as their degrees sum to 39. The three hubs all
have degree 13 by the cap and their degree sum. Thus the
degree-three leaf is shared and each hub has twelve private
leaves. The two bases, their root coordinate models and their
projection costs (45/14 and 111/40) are now fixed.

## A four-leaf low in K5,9 is impossible

In the K5,9 component a low's projected bit pattern consists
of marking a subset on just one side, replicated across the
other. Indeed different hub coordinates differ by one and
force all leaf coordinates equal; if hubs are constant,
instead mark the leaves. Projection of the marked indicator
to the alternating vector's orthogonal complement is unique.
For k marks the squared projected norm is k−k²/14; no
possible projection has at least five marks. Four hub marks
are excluded by Cauchy–Schwarz on the residual charge:
their (q,s) is (20/7,18/7). Three hub marks have q=33/14≥9/4
and see 27 highs. The [short-residual condition](../2026-12-07-order-325-short-residual-and-rank9/PROOF.md)
prevents them touching other highs, contradicting even total parity.

Suppose a low v has four leaf marks. Its 20 high neighbors
in K5,9 already exhaust its high neighbors: the component
projection q=20/7 leaves squared residual norm 1/7, less than
needed to touch any outside norm-two high. Those 20 induce
the line graph of K5,4 with 70 edges. Every other low neighbor
shares at most ten of these highs. A hub mark projection has
at most two marks and shares at most eight. A leaf mark
projection with at most two leaves shares at most ten. For a
three-leaf or four-leaf projection w to share more than ten,
its marked set must meet the four leaves in at least three.
The projected dot with v is then at least 15/7 or 13/7,
respectively. The residual norms are too small to reduce
either dot to one (compare their product to the respective
gap). This is impossible for distinct lows. Thus with 16
low neighbors, v lies in at most 70+16·10+binom(16,2)=350
triangles. The row identity requires (684+20)/2=352.
This excludes four leaf marks.

## A joint spectral resource inequality

Write s₁,s₂ for the low's dot with the common projection in
K5,9 and the 3-by-37 component; let e₁,e₂ be its squared
projection onto the zero-sum leaf sectors in those bases.
The K5,9 projection list is the indicator list just proved
with its excluded patterns removed. For 3-by-37 use the
[at-most-two signed unit mark gauge](../2026-12-07-order-325-balanced-trace-budget/PROOF.md).
The checker enumerates those marks and keeps only bit edge sums.
For each pair of component types, let q_i and h_i be the two
squared norms and high-neighbor counts. An actual low has
q₁+q₂≤3, h₁+h₂ even, and
(1−s₁−s₂)²≤(325/39−45/14−111/40)(3−q₁−q₂).
The latter is Cauchy–Schwarz for the residual off both
components. The exact checker finds fourteen scalar type
pairs after these filters and verifies for each that

    1036 s₁ + 720 s₂ + 333 e₁ + 666 e₂ ≤ 1368.

Sum this over the 241 lows. The graph vector sum gives
Σs₁=39·45/14−45 and Σs₂=39·111/40−39.
The zero-sum leaf sectors have trace at least nine times their
dimension. Subtract their high contributions to get
Σe₁≥(9−45/9)·8 and Σe₂≥(9−39/37)·36.
The summed left side is at least 334260, but the summed
right side is 1368·241=329688. This is a contradiction.
