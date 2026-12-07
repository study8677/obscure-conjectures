# The high graph in 36/37 cannot consist entirely of cocktail-party components

This is a scoped result for the order-325 degree-36/37 row.
Its high components cannot *all* be single-site petal components
(cocktail-party graphs). Mixed packings and the whole row are
not excluded by this proof.

Use the [singleton petal classification](../2026-12-07-order-325-petal-singleton-base-only/PROOF.md)
and [trace cost](../2026-12-07-order-325-petal-rich-trace/PROOF.md).
A component with k petals has 2k highs, k between four and
seven, squared common projection one, and fractional middle
trace at least 97/125. In the signed coordinates the common
projection is the owner axis unit vector. Every low is
either integral on this component (zero, or one on the owner
axis and zero on the private axes), or half-integral
(all coordinates ±1/2, the owner coordinate positive).
The latter has squared norm (k+1)/4, charge 1/2, and
touches exactly k highs. There are at least 28 half-integral
lows in each component, by the petal twin difference
argument. An integral low touches zero or all 2k highs.

If all components are of this kind, k=7 is impossible:
a half low on such a component has squared projection norm two,
so it cannot be half on another component (each uses at least
5/4). Its outside high-neighbor count is then even, in
contradiction to the seven highs at its own component and the
even total. Thus every component has at most twelve highs.
The 84 highs require at least seven components, and the
trace budget six allows at most seven (8·97/125>6).
All seven therefore have k=6.

## Count the paired lows

For k=6 a half projection has squared norm 7/4, so a low
has at most one such projection. Write h for the number
of lows that are half on some component; h≥196. An
integer-only low has at most two nonzero owner projections:
three would exhaust norm three with common charge three,
not one. A half low can have at most one nonzero integer
projection elsewhere since 7/4+2>3. Call a low with both
a half projection and one nonzero integer projection paired.
The sum of all low common charges on the seven components
is 7·39−84=189. Thus the number of nonzero integer owner
projections is 189−h/2.

An integer-only low with two nonzero projections has projection
norm squared two and residual charge −1. Two such lows
with the same support would need opposite unit residuals
(the full inner product is a bit), inconsistent with their
equal nonzero charge. Thus at most binom(7,2)=21 integer-only
lows have two marks. Among the 241−h integer-only lows,
their total marks are at most 241−h+21. There must be at
least h/2−73≥25 paired lows.

## Each integral target can support at most four paired lows

For a paired low, call its integral component the target
and its half component the source. Its projected norm squared
is 11/4 and projected charge is 3/2. The squared norm of the
common vector outside the seven components is 325/39−7=4/3.
The paired residual therefore has squared norm 1/4, and
after removing its common-vector part of squared norm 3/16
it has squared norm 1/16. Any two paired residuals have dot
in [1/8,1/4] by Cauchy–Schwarz and their equal charge −1/2.

Two paired lows with the same target and different sources
would have projection dot one and strictly positive residual
dot, which is impossible. For one fixed target and source,
the projected dot is 11/4−d/2, where d is the Hamming
distance of the six private signs. With residual dot in
[1/8,1/4] and integer full dot zero or one, the only
possibilities are d=4 or d=6. The six-coordinate sign
vectors therefore have pair dots at most −2. For N such
vectors the squared norm of their sum is at most
6N−2N(N−1), so N≤4. Since there are at least 25 paired
lows, all seven targets must occur.

## Contradiction with the two-mark integer lows

An integer-only low with two marks has residual squared
norm one and residual charge −1. Against a paired residual
its residual dot is at least 1/4: the common-vector parts
pair to 3/8, and the remaining squared norms are 1/4 and
1/16. It cannot mark a paired low's target, since the
projection dot would then be at least one. All seven
targets occur, so no integer-only low has two marks.
The number of paired lows needed is now at least
189−h/2−(241−h)=h/2−52≥46, but the seven targets
can supply at most 28. This contradiction excludes
the all-cocktail-party packing.
