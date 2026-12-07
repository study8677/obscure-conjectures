# A mixed E7 / 40 / 28 packing in the order-325 degree 36/37 row

We rule out a rank-seven E7 component of 16 highs and common
projection squared norm two, together with two ordinary components:
an all-even 5-by-10 bipartite base of 40 edges, and an all-even
4-by-12 bipartite base of 28 edges. Use the
[compressed-frame formula](../2026-12-07-order-325-balanced-trace-budget/PROOF.md)
and the [high-degree and parity constraints](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md).

## The norm-two E7 trace bound

In the standard E7 simple-root model, let A be the Gram matrix
and B=2A⁻¹. The common projection P pairs to one with every high
root and thus pairs integrally with the root lattice they
generate. With P²=2 its simple-root evaluations w are integers in
[−2,2] by Cauchy–Schwarz. The checker lists them by wᵀBw=4,
and verifies they are exactly the evaluations of the 126 E7 roots.
It constructs the roots by simple reflections and checks their
orbit is transitive. We may therefore fix P to the first root.

The section of roots pairing to one with P has size 32. The
checked Gram matrix pairs them into 16 disjoint pairs of dot −1.
Distinct high roots have dot either zero or one, so a 16-high
section must choose exactly one endpoint per pair. Enumerate
all 2¹⁶ choices, retaining 5,376 with even induced degrees at
least six. Greedy rational elimination shows 5,364 have rank
seven. The others cannot represent this E7 component.

For a retained section, the projection y of a low is determined
by its seven bits on any independent retained basis. The
checker caches these 128 assignments per basis. With components
c of y in that root basis, q=||y||² is the dot of c with the
basis bits, and s=y·P is the sum of c, since all basis roots
pair to one with P. For any assignment with q≤3 and q<s,
the checker shows a retained root's evaluation is not a bit.
Hence every actual low satisfies q≥s; no residual filtering or
rounding is needed. By the vector sum identity Σ_lows s
=39·2−16=62. Adding the high trace 32, subtracting 9·7 and
the global common correction 30·39·2/325=36/5, then dividing
by 25 gives the fractional middle trace bound 119/125.

## The two ordinary trace bounds

For 5-by-10 with 40 edges all leaves have degree four.
Their single omissions have even counts at each hub. Each
hub has degree at least four by the line-graph degree
minimum, so omissions per hub are at most six. Sorting the
five counts gives five profiles. For 4-by-12 with 28 edges,
ten leaves have degree two and two degree four. Their omitted
pairs have even totals at each hub. Each hub has degree at
least six: a smaller degree hub could only meet the two
degree-four leaves, making its degree at most two, which
is itself too small for an edge to a degree-four leaf.
Enumerating all possible pair counts modulo hub permutations
gives eleven profiles after filtering.

Apply the [sector and multiplicity replay](../2026-12-07-order-325-two-more-ordinary-packings/PROOF.md).
If u_B and v_B are the leaf coordinate sum and zero-sum
squared norm, compare q to (7/5)u_B+(4/9)v_B for 5-by-10.
For 4-by-12 compare to
(21/16)u_B−(3/40)u_X+(9/20)v_B+(1/4)v_X,
where X is the degree-two subset and u_X,v_X are its
analogous quantities. Charge every positive deficit using
the residual multiplicity cap. The weakest low-trace bounds
are 418/3 and 627/4, giving fractional middle traces at
least 244/75 and 1339/500.

The orthogonal component spans thus consume at least
119/125+244/75+1339/500=413/60>6, the full budget.
This rules out the specified packing, not the entire row.
