# Pure mark packing on the small base

This checkpoint proves additional count bounds in the nine remaining
profiles of this order-325 mixed family, not a full exclusion.

A low that marks k sites on the eight-site side of K₂,₈, with no
other marks, has projected squared norm k−k²/10. Its exterior
squared norm is d=3−k+k²/10 and charge is x=1−k/5.
If two marks intersect in ℓ sites, their high dot is ℓ−k²/10.
Their exterior dot must therefore be congruent to d modulo 1, and
its absolute value is at most d.

For k=3, 4, 6 or 7 the only exterior possibilities are d and d−1.
Equality in the first case means the two exterior vectors coincide.
Thus equal exterior vectors give an equivalence class, and the dot
between distinct classes is d−1. Representatives of m classes
have sum of squared norm m d+m(m−1)(d−1) and common charge m x.
Nonnegativity gives m≤2 for k=4 or 6. For k=3 or 7, Cauchy instead
gives m≤R/(4/25+R/10)≤3 in the checked profiles.

For k=3, marking subsets have intersection 0 or 1 within a class
and 1 or 2 across classes. For k=4 the corresponding pairs of
allowed intersections are {1,2} and {2,3}. Repeated marked subsets
cannot occur. An exact finite clique enumeration on the colored
subsets gives caps 11 and 9, respectively. The first vertex may
be fixed to the first subset and color by symmetry under
permutations of the eight sites and colors. Greedy coloring of
the candidates gives a valid upper bound on every unsearched
clique; the verifier reproduces the exact maxima.

For k=5, the exterior dot is ±1/2 and the exterior squared norm is
1/2, so all exterior vectors are equal up to sign. Complementary
triples meet in at most one point within a sign, and in one or two
points across signs. The signed eight-site clique calculation gives
cap 10. For k=6 the complementary pairs within each exterior class
are disjoint, giving four per class and cap 8. For k=7 even two
different marks in one exterior class are impossible, giving cap 3.
For k=8 there is only one marking, and all distinct lows of that type
have exterior dot −3/5. Cauchy on their sum gives
m≤2/(3/5+9/(25R)).

The additional pure-star bounds use the same
[complement triple packing](../2026-12-07-order-325-star-complement-packing/PROOF.md)
for eight of 11 or ten of 13 sites. The standard-library verifier
checks the slot signatures, the finite maxima and the integer bounds,
then replays 24 additional exact bound certificates under these caps
and the previous six-sign constraints. No whole profile is excluded
by this checkpoint.
