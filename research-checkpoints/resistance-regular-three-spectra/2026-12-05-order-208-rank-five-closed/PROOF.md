# Exact directional screen and the first order-208 spectrum closure

Use the [first local floors](../2026-12-05-order-208-first-floors/PROOF.md)
and the [degree-30 generalized-line exclusion](../2026-12-05-order-208-rank-five-k10/PROOF.md).
Write m=D−k for the number of high neighbors of a marked degree-D
vertex with k low neighbors, e for the edges in its high neighborhood,
c for the sum of the low masks' sizes, and l for the edges among the
marked lows. In the degree-24 case k is odd and already at least
five. In the degree-30 case k is even and already at least ten.
We deal with their equality cases.

## A directional bound for an exceptional high neighborhood

The first checkpoint embeds every exceptional component into E8,
fixes its marked root u, and takes one vector at most from each of
the 28 pairs of possible high neighbors v↔u−v. Set
(z=sum(v-u/2)). It lies in u-perpendicular and has integral dot
products with the roots of E7 in that perpendicular space:
the sum of the v lies in the integral E8 lattice, and u is
perpendicular to those roots. Its squared norm lies in
([2m+2e_{min}-m^2/2,,6m]). Also (|z|^2+m^2/2) is even,
being the squared norm of an E8 lattice vector.

E8's Weyl group is transitive on its roots, so fix u=e₁+e₂.
The E7 reflections fix u and preserve the candidate pairs.
They move z into a dominant chamber for the E7 root subsystem.
If a_i are its seven simple roots, y_i=z·a_i are then
nonnegative integers, and (|z|^2=y^mathsf{T}H y), with H
the inverse of their Gram matrix. The generator obtains simple
roots as the indecomposable positive roots for a regular integer
direction. All entries of H are positive; recursion in the
nonnegative y coordinates therefore cannot discard any vector
under the norm bound. It uses only exact rational operations.

For a proposed z, take the 28 absolute pair scores
(|zcdot(v-u/2)|), one per pair. The sum of the largest m
scores must reach (|z|^2), since z is the sum of m of the
signed projected roots. For (m,e_min)=(19,125) and (20,133)
respectively, none of the 73 or 155 dominant vectors meeting
the norm and parity bounds passes that score inequality.
This rules out these exceptional high neighborhoods.

## Degrees 29/30: no k=10 at all

The earlier checkpoint already rules out generalized-line
components at k=10. In an exceptional component the mark has
m=20, T=337, and all low masks are subsets of those twenty highs.
Thus c≤200 and c+2l≤210 by the mixed codegree cap. From
(e+c+l=337) it follows that e≥132. At equality c=200 is
necessary, so each of the ten low masks is full. A pair of those
lows then has at least 21 common neighbors, including the marked
high, contradicting the low-pair codegree cap 20. Hence e≥133,
the impossible case of the directional screen.

Every one of the 136 highs would now need at least twelve
low neighbors. Yet the Rayleigh quotient of L on a vector
constant on each degree class bounds the mixed edge count
by (32cdot136cdot72/208=19584/13<1632). The spectrum
with degrees 29/30 is therefore excluded.

## Degrees 23/24: no k=5

An exceptional mark has m=19, T=200, and mixed cap 15, which
requires e≥125. The directional screen excludes it. An attachment
mark would have 19 common highs with its opposite, beyond the
nonedge cap 16. For an ordinary marked base edge the endpoint
weights sum to 21, with larger weight at most 20. The base is
bipartite by weight parity and has no shared base leaves. The
local triangle bound leaves the ordinary weight pairs (1,20),
(2,19), (3,18). Attachments need an odd host weight, because
their high degree is weight minus two and all high degrees
are odd. They also need weight at most 18 by the high-nonedge
cap and at least 13 by the minimum high degree eleven.
None of the endpoints in the retained cases can host them.

For each pure star the same projection and codegree counting
as in the degree-30 generalized-line checkpoint applies,
using high-edge cap 18 and mixed cap 15. The exact counts in
the certificate give mixed triangle upper bounds 20, 25, 45,
whereas 29, 47, 63 are required. Thus k≥7 in the only remaining
order-208 spectrum. No overall closure of that spectrum is claimed.
