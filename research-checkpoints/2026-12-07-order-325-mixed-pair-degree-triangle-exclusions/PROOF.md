# Pair, degree and triangle constraints in the one-base mixed batch

The [previous census](../2026-12-07-order-325-one-complete-base-with-cocktails/PROOF.md)
leaves 41 profiles in the degree-36/37 row with exactly
one non-star complete bipartite base, cocktail-party components,
and possibly ordinary stars. The following independent
tests exclude six more profiles of that particular family.

## Exact pair and triangle filters

Regenerate the low types and all aligned component-slot
layouts that give each type. In a complete bipartite
component, if counts a,b are on the same side with
overlap j, their projected dot is j−ab/v where v is
the base size, and their number of common marked highs
is j times the opposite side size. If markings are on
opposite sides, their dot is ab/v and their number of
common marked highs is ab. A star is the same description
with only leaf marks. For two cocktail halves on k petals
at distance j, their dot is (k+1−2j)/4 and their common
marked high count is k−j. For owner/half and owner/owner
these pairs are respectively (1/2,k) and (1,2k).
Zero slots contribute zero. The checker enumerates all
relative permutations of copies of one component type
and all overlaps or distances on paired slots.

For two lows with projected squared norms q,q' and
residual common charges a,b, the exterior dot is within
sqrt((3−q−a²/R)(3−q'−b²/R)) of ab/R, by subtracting the
common exterior direction of squared norm R. Combining
this interval with the possible component dots bounds
which bits the pair may realize. For bit one keep the
maximum simultaneous high-neighborhood overlap over
its permitted choices. These are necessary bounds:
the candidate layouts need not be jointly realizable.

A low with k high neighbors has d=36−k low neighbors
and T=(684+k)/2 triangles by the
[parity identities](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md).
Its triangles with two highs are the edges of the induced
high-neighborhood graph, H. For ordinary complete bases
the marked highs induce the line graph of a complete
bipartite base with the number of marked sites on one
side; for a cocktail mark all highs occur, and for a
half they induce a clique. These give the exact H per
layout. Use its maximum over the layouts of the type.
If L is the largest high overlap of any possible low
neighbor, then there are at most H+dL+C(d,2) triangles;
types with this below T are impossible. For a type with
no possible low edge, positive d is already impossible.

## Branch certificates

Retain the preceding linear constraints on type frequencies.
For a positive type i of low degree d, its possible
neighbor types must have total frequency at least d,
and the types forced adjacent must have total frequency
at most d; subtract one to omit the chosen low precisely
when the count includes its own type. This is the same
[activated degree test](../2026-12-07-order-325-last-two-complete-base-star-overlays/PROOF.md).
Any two types with neither bit possible cannot coexist.
A self-incompatible type has frequency at most one.

Split by zero versus positive frequency, enforcing all
pair conflicts on the positive side when specified, or
by consecutive integer bounds n≤m and n≥m+1. These
cover all actual integer frequencies. At each reached
leaf an explicit integer weight vector is nonpositive
on all retained types but positive on the established
necessary totals. The checker recomputes all bound rows
and verifies every inequality in exact rational arithmetic;
no optimizer is needed for replay.

The six published trees contain 110 internal splits and
116 rational leaves. They eliminate six of the 41 prior
profiles, leaving 35 in this family only.
