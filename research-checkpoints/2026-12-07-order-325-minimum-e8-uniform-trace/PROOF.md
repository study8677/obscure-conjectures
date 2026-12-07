# A uniform positive trace charge for genuine minimum-cost E8

We handle ten and twelve highs at minimum E8 cost two, and combine
with the earlier verified size restrictions. This is a component
result for the two order-325 rows, not a full spectrum exclusion.
Use the [root fixture and affine enumeration](../2026-12-07-order-325-minimum-e8-order24-trace/PROOF.md)
and the [odd-order exhaust](../2026-12-07-order-325-minimum-e8-odd-exhaust/PROOF.md).
Every genuinely nonordinary minimum-cost E8 section has even
order at most 24. The minimum induced high degree six forces
at least seven highs, and at size eight every high induced
degree would be six by evenness. The graph would then be
a cocktail-party graph with four petals, of rank five as in the
[singleton-base proof](../2026-12-07-order-325-petal-singleton-base-only/PROOF.md),
not rank eight.

## A structural obstruction from a unit central projection

Suppose a rank-eight selection admits a unit vector y with
p·y=1 and bit evaluations on every retained root. Then y and
p−y are orthonormal since ||p||²=2; the retained roots pair
to exactly one with one of these vectors, and zero with
the other. Sort roots into the two corresponding groups.
Subtract the group unit vector from each root. The residual
has norm one. Within a group any two distinct residuals
have dot zero or −1; across groups they have dot zero or one.
Thus the residuals are on mutually orthogonal unit axes,
with opposite signs possible only within a group and equal
signs repeated only across groups. Globally reorient an axis
so its common sign is positive if it is not one of the
antipodal axes.

Each antipodal axis is a private petal at that group's site,
and the other axes are ordinary leaf sites in the bipartite
base with the two group sites as hubs. Both groups occur:
if one did not, all retained roots would be orthogonal to its
group unit vector, contradicting rank eight. The high component
is connected, so at least one axis is shared across groups,
giving ordinary base edges. If there is an antipodal axis
the resulting petal base with ordinary edges is excluded by
the linked petal proof. If there is none, all retained roots
are ordinary, and in fact orthogonal to the signed side
indicator in their coordinate span, again precluding rank eight
in these coordinates. There is no genuinely nonordinary
rank-eight selection with such a central unit vector.

## Sizes ten and twelve and the resulting bound

The exact C++ replay finds 219,450 parity-compatible omissions
in eight orbits at size ten, and 477,099 in ten orbits at size
twelve. The rank of the reference roots together with p bounds
all orientations because the complementary root is p minus
the reference root. At size ten four orbits are deficient
by this test, and at twelve two are deficient. Apply affine
deficit enumeration to each other orbit. The checker finds
one twelve-high orbit with a central unit obstruction; all
its retained pairs admit both complementary unit projections
because their reference evaluations are already bits.
It is impossible by the preceding argument. The only other
candidate with s in {1,2}, besides y=p, that can arise is a
norm-three type at s=2; it is killed by residual charge:
q=3 means no residual but the required charge 1−s is nonzero.
In all remaining orbits every noncentral deficit fails on the
forced orientation's evenness or minimum-degree requirement.
Thus only y=p can contribute a deficit.

The deficit 2s−q=2 of p occurs at most once by the nonzero
residual charge and opposite-unit-residual argument. The trace
bounds for genuine sections at sizes ten and twelve are thus
302/105 and 374/125 in the two rows. The same bounds apply
to genuine sections at [14](../2026-12-07-order-325-minimum-e8-order13-15/PROOF.md), [16](../2026-12-07-order-325-minimum-e8-order16/PROOF.md), [18](../2026-12-07-order-325-minimum-e8-order17-18/PROOF.md), [20](../2026-12-07-order-325-minimum-e8-order20-21/PROOF.md), [22](../2026-12-07-order-325-minimum-e8-order22-23/PROOF.md), and [24](../2026-12-07-order-325-minimum-e8-order24-trace/PROOF.md) highs
by the corresponding verified checkpoints. Hence any genuinely
nonordinary E8 component at minimum cost two has these
positive fractional middle-trace lower bounds.
