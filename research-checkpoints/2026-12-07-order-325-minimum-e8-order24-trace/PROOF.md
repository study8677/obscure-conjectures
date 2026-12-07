# A fractional trace bound for the 24-high minimum-cost E8 section

This is a component bound, not an exclusion of either entire degree row.
Use the earlier [E8 root section and switching setup](../2026-12-07-order-325-minimum-e8-high-orders/PROOF.md),
[minimum induced high degree six](../2026-12-07-five-spectral-rows-high-minimum-degree/PROOF.md)
and [fractional frame trace](../2026-12-07-order-325-balanced-trace-budget/PROOF.md).
The component spans an eight-dimensional space U, has 24 high vectors
and common projection p=(1,1,0,0,0,0,0,0), with squared norm two. Highs
are chosen from the E8 roots pairing to one with p; at most one root
from each of the 28 complementary pairs {r,p−r} is used.

## Fixing the omitted four pairs

Represent roots in twice their Euclidean coordinates in the script.
For each four-pair omission, order the remaining pairs and take one
reference member in each. Between distinct pairs switching exactly one
of the chosen members toggles the adjacency bit, since the two
inner products sum to one. With 24 pairs, switching changes the degree
parity at every site by the same bit, the parity of the number of
switches. Indeed if the switch flags are xᵢ, the parity change at i is
sum over j≠i of (xᵢ+xⱼ), which equals the total switch parity because
24 is even. Thus the reference degrees must have one common parity.

The script checks all four-pair omissions. The 315 omissions of common
parity form one orbit, certified by reachability under the 63
reflections in the E8 roots perpendicular to p (one reflection per
opposite root pair). In doubled coordinates a reflection in v sends r
to r−(r·v)v/4. These lattice isometries fix p and act on the 28 pairs.
Only the smallest omission in that orbit needs further calculation.

## Enumerating all projections that can reduce the trace

For a projected low y let s=p·y and q=y·y. Only q<2s can reduce the
trace under the comparison q≥2s. By Cauchy–Schwarz and q≤3, it suffices
to consider 0<s and s²≤6. For a reference member r, existence of a
choice from its pair with a bit evaluation is equivalent to
r·y belonging to {0,1,s,s−1}.

Choose seven reference members independent together with p; exact
elimination certifies the rank. For each of the 4⁷ choices of affine
evaluation at these seven members and with p·y=s, solve for the
affine line y(s). For any other reference member, the condition is
either satisfied identically by one affine option or forces s into
a finite set of equality points. Intersect these finite sets, then
check s and q and the allowed choice in each pair. This enumerates
all relevant isolated values.

If every member's condition is identically satisfied by some option,
it remains to consider the possible intersections of those affine
options. Their only possible intersections occur at s=0,1,2.
For s outside these values, only the identical option can apply.
It fixes the selected root in each pair and each selected root pairs
to a constant bit with y(s). Their span is then perpendicular to
the nonzero linear coefficient of y(s) (nonzero because p·y(s)=s),
contrary to rank eight. Thus in the identically satisfied case we
only test s=1 and 2; s=0 cannot have q<2s.

The exact replay finds just one deficit projection with s in {1,2},
namely y=p. All other possible deficits force the whole orientation,
since only one root in each pair can yield a bit at such an s.
The checker applies even induced degree and minimum induced degree
six to each forced orientation. The surviving non-p deficits all
have (s,q)=(3/2,2). There are 72 orientations with such deficits,
each with eight deficit projections y. The checker further certifies
that those eight p−y are orthonormal and that each selected root
has exactly two entries one and all others zero in this basis.
In other words these orientations have ordinary simple line-graph
coordinates. A section not representable in ordinary coordinates
therefore has no non-p deficit.

## Summing over the lows

Each q=2 projection with s≠1 can occur at most once. Two lifts of it
would have residuals of norm one and mutual full dot zero or one.
Their projected dot is two, so the residuals would be opposite.
This is impossible because both residuals have the same nonzero
dot 1−s with the common vector outside U.

The eight projections contributing at most one each and y=p
contributing at most two give a total deficit of at most 10;
if the coordinates cannot be made ordinary it is at most two.
Let D be the applicable deficit bound. The vector sum is M P,
where M=35 or 39 in the two rows and P projects to p. Each high in
the block contributes one to the p-dot sum and every other high
contributes zero. Thus the low s-values sum to 2M−24. The compressed
trace of the frame on U is at least 2·24+2(2M−24)−D=4M−D.

The trace identity writes that same trace as
72+(M−14)t_U+(M−9)2M/325, where t_U is the fractional middle trace.
For D=10 this yields 262/105 and 334/125 in the two rows. If the
component does not have ordinary coordinates, D=2 raises these
bounds to 302/105 and 374/125. Neither bound alone excludes an entire row.
