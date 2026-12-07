# No odd-order, genuinely nonordinary minimum-cost E8 component

Minimum cost here is squared common projection two. The previous
[24-high cap](../2026-12-07-order-325-o8-missing-triangle-excluded/PROOF.md)
eliminates larger orders for genuinely nonordinary minimum-cost
E8. The minimum induced degree six means at least seven highs;
seven highs cannot span rank eight. The previously verified cases
already cover [13 and 15](../2026-12-07-order-325-minimum-e8-order13-15/PROOF.md),
[17](../2026-12-07-order-325-minimum-e8-order17-18/PROOF.md),
[19](../2026-12-07-order-325-minimum-e8-order19/PROOF.md),
and [23](../2026-12-07-order-325-minimum-e8-order22-23/PROOF.md).
For order 21 use its separate [20–21 checkpoint](../2026-12-07-order-325-minimum-e8-order20-21/PROOF.md).
Thus nine and eleven highs are the only missing odd sizes.

Use the complementary-pair E8 fixture and the odd-order switch
identity: for each omission set parity fixes the orientation up
to simultaneous reversal, which is an isometry fixing the
common projection. Filter by minimum induced degree six.
The exact C++ replay finds 20,160 admissible omitted sets in
one root-reflection orbit at nine highs, and 272,160 in three
orbits at eleven highs. The complementary pair representatives,
masks, and switches are recorded. Exact rational rank on the
four retained root matrices is seven in every case. Thus no
rank-eight section occurs at nine or eleven highs.

Combining the size bounds and the verified intermediate sizes,
every possible odd-order minimum-cost E8 section either has
rank below eight or is ordinary. This does not exclude
the entire spectral rows.
