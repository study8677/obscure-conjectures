# Capacity of C6 half lows with an additional integral owner mark

Use the [star/cocktail projection rules](../2026-12-07-order-325-star-cocktail-farkas-certificates/PROOF.md),
[absence of C7](../2026-12-07-order-325-no-c7-in-mixed-batch/PROOF.md)
and the [C4+C6 half pair exclusion](../2026-12-07-order-325-no-c4-c6-paired-halves/PROOF.md).
All statements below concern the residual batch of mixed
star/cocktail-party profiles for order 325, degree 36/37.

Write R for the squared norm of the common direction off all
high component spans. A C6 half has squared norm 7/4 and
even high count six. It can be alone or be accompanied by a
single integral owner mark on a different cocktail component.
Indeed, any two further nonzero projections cost at least
2·7/8, and a further half would exceed the budget or be the
forbidden C4+C6 pair. A positive even mark count on a star
of size s is between 2 and s−1; the concave star norm has
minimum 2−4/(s+1)≥3/2 there, too large to complement a C6
half. Call a C6 half with another owner mark a paired low.
It has residual squared norm 1/4 and residual common pairing
−1/2. Existence requires R≥1 by Cauchy–Schwarz.

## A single source and a limited target set when R<2

Consider 1≤R<2. Two paired residuals have dot at least
1/(2R)−1/4>0 and at most 1/4: remove their identical
projection onto the residual common direction, then use
Cauchy–Schwarz. Two paired lows from different C6 sources
have component dot in {0,1/2,1}. Contributions come only
from a common integral target or a source of one being the
target of the other. The residual interval makes their full
dot not a bit. There is therefore one C6 source for all
paired lows if any exist.

A low half on a different C6 component must be half-only.
Its residual squared norm is 5/4 and its residual common
pairing is +1/2. Its residual dot with a paired low lies in
the interval centered at −1/(4R) of radius
sqrt((R−1)(5R−1))/(4R). Since
(2R−1)²−(R−1)(5R−1)=R(2−R)>0,
that interval lies strictly within (−1/2,1/2). If the
other C6 were the integral target, the component dot
would be 1/2, hence the full dot could not be a bit.
Every C6 has half lows, so no C6 can be a target. The
remaining targets are C4 and C5 owner axes.

If R<6/5, then additionally (R−1)(5R−1)<1, so the
interval of residual dots is strictly negative. A half-only
low on any other C6 has component dot zero (its source
cannot be a target). Thus if there are at least two C6s
and R<6/5, no paired low can occur at all.

## The six-bit word bound

For two paired lows of the unique source, their component
dot is 7/4−d/2 for distinct targets and 11/4−d/2 for a
common target, where d counts private sign differences on
C6. Their strictly positive residual dot at most 1/4
can give a bit only at the endpoint 1/4. It follows that
distances are 2 or 4 across targets and 4 or 6 within a
target. The words are distinct and lie in one 32-word
even-distance parity class, with 16 antipodal pairs.

A target without a distance-six pair can receive at most
four words, by squaring the sum of their length-six sign
vectors (distinct dots are at most −2). A target with a
distance-six pair can receive only those two, because a
third word's two distances to antipodes sum to six.
Also two antipodes can only use the same target. For t
potential targets and a fully occupied antipodal pairs,
the number of paired lows is at most both 16+a (counting
from antipodal pairs) and 4t−2a (counting at targets).
The cap is thus the maximum of their minimum over integer
a from 0 to t. Here t counts only C4 and C5 components.

## Exact effect on the batch

Remove C6-target paired types when R<2, and all paired
types when R<6/5 with at least two C6s. Add the paired
count cap to the preexisting linear tests. When R≥2
the paired count cap is the trivial total 241 instead and
no target rule is imposed. The checker stores the negative
paired count as an additional lower-bounded term, so
witnesses can use it with a nonnegative weight. It checks
the two separation witnesses on every admissible type and
then on the necessary graph-wide totals. Both margins are
exactly one. This excludes two of the 29 previous mixed
profiles, leaving 27 in that batch only.
