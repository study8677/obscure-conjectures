# No norm-two 15-high E7 and no even 4-by-8 base of size 22

Both statements concern the order-325 degree 36/37 row. Neither
is a resolution of that row.

## E7 of size fifteen

Use the [norm-two root section](../2026-12-07-order-325-e7-norm-two-mixed-packing/PROOF.md).
The exact replay verifies the same norm-two dual census,
transitive root orbit, and partition of the 32 unit-pairing
roots into 16 pairs of dot −1. A size-15 set of high roots
with no negative pair chooses one root from 15 pairs and
none from the last pair. Enumerate the 16 choices of the
missing pair and the 2¹⁵ choices of its complements' signs.
Exactly 32 retained sets have even induced degrees all at least
six, as required by the row. In each, greedily add roots whose
Gram matrix with the previously kept roots is nonsingular.
A rejected root is in the span of the current basis, so cannot
be needed to increase the rank later. The exact rational Gram
elimination gives rank six in each of the 32 cases. None has
rank seven as required for a genuine E7 component.

## All-even 4-by-8 size twenty-two

A connected simple bipartite base with parts 4 and 8 and all
degrees even has leaves of degree two or four. With 22 edges
there are five degree-two leaves and three degree-four leaves.
A hub of degree less than six would have degree two or four.
The degree-two case is impossible because it meets all three
degree-four leaves. A hub of degree four meets at least one
degree-two leaf, giving an edge whose induced line degree is
4+2−2=4, below six. Hence every hub has degree at least six,
and the hub degree sum would be at least 24, not 22.

The script independently enumerates the six pair counts of
the five omitted hub pairs. All 24 count vectors with even
positive hub degrees have minimum hub degree four. In
particular no packing can use even a single such component,
including the diagnostic 14+22+22+13+13 mixture.
