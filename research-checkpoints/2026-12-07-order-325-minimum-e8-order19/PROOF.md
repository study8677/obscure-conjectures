# No genuinely nonordinary minimum-cost E8 section with 19 highs

Use the [21-high proof](../2026-12-07-order-325-minimum-e8-order20-21/PROOF.md)
and the [root section and switch rules](../2026-12-07-order-325-minimum-e8-order24-trace/PROOF.md)
for the squared common projection cost two. A 19-high selection
chooses one root in each of 19 distinct complementary pairs,
omitting nine of the 28 pairs. Since the selected count is odd,
even induced degrees determine the switches up to simultaneous
reversal, an isometry fixing the common vector. In each case
test also minimum induced degree six.

The first Python script enumerates all admissible omissions and
their orbits under the 63 explicit reflections on the section.
It tests every omitted set, traverses using reflection maps, and
records the smallest representative of each orbit. There are
4,595,220 admissible omissions in 22 orbits. The full replay log
records the exact orbit sizes, masks, and switch orientations.

The second script checks all 22 representatives over the rationals.
Seven are rank seven, not rank-eight E8. In each of the remaining
15 it solves the 256 bit systems on an independent basis of eight
retained roots. The eight unit projections pairing to 1/2 with
the common projection and pairing to bits on all retained roots
are orthonormal. Every retained root is the sum of two distinct
basis vectors in these ordinary coordinates, as checked directly.
Thus there is no genuinely nonordinary minimum-cost E8 component
of this size in either row. This does not exclude either whole row.
