# Testing two distinct low vectors gives five further mixed exclusions

We work in the degree-36/37 row at order 325, in the six packings
surviving the [C5 matching test](../2026-12-07-order-325-c5-half-pair-matching/PROOF.md).
That checkpoint leaves seven branches in total because one
packing has two matching-size choices. We exclude six branches:
five are the last branch of their respective packing.

## Necessary two-low compatibility

Keep the same exact low type features as before, but when
enumerating the features, record every component slot layout
that can give those features. A star slot records its marked
leaf count. A cocktail slot is zero, an owner mark, or a half.
For two feature types, fix the first layout up to permutation
of equal components, and enumerate every alignment of the
second within each group of equal components. The solver and
the checker do not assume a particular matching of equal
components in an actual graph.

For a star on s leaves, two marked subsets of sizes a,b can
overlap in j leaves only for max(0,a+b−s)≤j≤min(a,b).
Their projected dot is j−ab/(s+1). For a cocktail component
with k petals, two marks give dot 1; mark and half give
1/2; two halves give (k+1−2j)/4 for some 0≤j≤k, according
to their private-sign distance. Anything paired with zero
contributes zero. Summing all these possibilities for a
layout yields a finite superset of the possible component
dots D.

Let R be the squared norm of the common vector outside the
high spans, q and q' the squared projected norms of the two
lows, and a and b their residual common pairings. If R>0 the
residual dot lies within radius sqrt(T) of ab/R, where

    T=(3−q−a²/R)(3−q'−b²/R).

This is Cauchy–Schwarz after removing the common direction.
If R=0 the single-type test makes a=b=0; instead use center
zero and T=(3−q)(3−q'). For every possible D test, exactly,
whether either bit can be reached by adding a residual dot in
that interval. If there is no possibility for any layout,
a pair of distinct lows cannot have these two types. For
unlike types this means at least one count is zero; for a
conflicting type with itself its count is at most one.

## Moment features within repeated groups

In addition to the [group common-direction moments](../2026-12-07-order-325-mixed-common-moment-caps/PROOF.md),
use two sums for each group of r identical components.
Write s_i for the charge of an individual component slot.
First use the sum of the squared individual charges, by
testing each component common direction separately. Also
use the sum of squared pair contrasts, which is
r Σ_i s_i²−(Σ_i s_i)². This results from summing the
common-direction tests for all pair differences. For a
component common cost c and h highs, the individual tests
have squared test norm c, common dot c and high contribution
h; the difference tests have these values 2c, zero and 2h,
respectively. Both upper and lower constraints are valid by
the preceding two-sided frame formula.

## Certificate replay

For each of the six certified branches, impose each self
cap and split on a conflicting unlike pair: the left child
forbids the first type, the right child forbids the second.
Every actual vector multiset must obey at least one child.
At a leaf a sparse integer linear certificate is nonpositive
on all remaining types and strictly positive on the
necessary totals. The replay recomputes all conflicts and
checks every leaf in exact rational arithmetic. There are
15 splits and 21 leaves over the six closed branches.

The only uncertified packing is 4 S13 + 2 C5 + 1 C6.
Its one-pair branch is closed here; the zero-pair branch
remains. This says nothing about whether that branch is
realizable or whether other high-component families exist.
