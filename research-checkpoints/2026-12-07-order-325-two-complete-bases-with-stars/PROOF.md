# Two complete bipartite components with the remaining components stars

Consider the high graph in the order-325 degree-36/37 row.
It is proposed to contain exactly two ordinary components
from complete bipartite bases whose sides both have size
at least two, and all remaining components are ordinary
stars. We examine this restricted family.

Use the [one complete base census](../2026-12-07-order-325-one-complete-base-with-stars/PROOF.md)
for the component bounds and exact type construction.
In each complete bipartite base the part sizes lie from
two to nine, have equal parity, and sum to at least eight.
The stars have sizes 7, 9, 11 or 13. Choose an unordered
pair of complete bipartite sizes, allowing repetition,
then star counts with a total of 84 high vertices. Sum the
component squared common costs and require that they do
not exceed 25/3; sum the star-only fractional middle trace
lower bounds and require at most six. There are exactly
155 profiles left by these filters.

Apply the same bit-pattern description as for a single
complete base: only zero or a marked subset on one
side. Keep the two complete bases as separate directions,
even if their sizes agree. Group repeated stars of a
given size. A nonzero projected norm is at least 7/8,
so there are at most three nonzero component slots in
a type. Check the norm bound, parity and residual Cauchy
inequality, and exclude odd component high count when
that component's squared projection is at least 9/4 by
the short residual condition. These are all necessary
filters, not realization tests.

For each surviving low type compute the two angular
sector contributions for each complete base, and the
leaf angular energies for the star groups. Use the
exact common charges, angular trace lower bounds after
deducting the highs, and the
[common-direction moment bounds](../2026-12-07-order-325-mixed-common-moment-caps/PROOF.md)
for the unit directions and their pairwise sums and
differences, including the common residual direction.
The projected trace cap uses the sum of component ranks,
the full middle budget six, and the common cost
correction, minus 168 for the high contribution.

The 154 supplied integer-weight witnesses are verified
on every rational low type and on the necessary totals.
Each has nonnegative weights on inequalities, nonpositive
value per allowed type, but strictly positive required
total. Thus these packings are impossible. The only
profile without such a witness here has two K2,8 bases
and four 13-edge stars. The other high-component families
and the full degree-36/37 row are not addressed.
