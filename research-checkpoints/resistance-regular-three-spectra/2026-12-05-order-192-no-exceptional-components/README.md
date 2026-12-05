# Degree 21/22 at order 192: no exceptional high component

This eliminates all exceptional high-induced components in both remaining
degree-21/22 spectra (positive roots 4, 16, 24, with multiplicity four or five
at 4). Every high-induced component must be an ordinary line graph.
This does not exclude either spectrum. See the
[previous structural reduction](../2026-12-05-order-192-exceptional-centers)
for the frame premises and reduction to one E7 center.

Run `bash replay.sh` with Python 3 and a C++17 compiler. It independently
regenerates the [certificate](certificates/e7.json), including 2,692 high
supports, seven orbits, exact bounded integer projection populations and
the final incompatible pairs and the E8 pair budget. No numerical solver is used.

## High supports and low projections

In the Gram representation H=24I−L, high-induced vertices have even
internal degrees at least 12. The preceding reduction shows the only
possible E7 center is its norm-squared-3/2 minuscule weight c. The
corresponding 27-root slice has all distinct dots zero or one. Enumerate
all subsets of these 27 roots and keep exactly the nonempty ones
whose induced degrees are even and at least 12. Reflections in the
six simple roots orthogonal to c permute this slice and transport all
remaining conditions, so a representative of each orbit suffices.

Since these high rows generate the full E7 lattice, a low projection
belongs to its dual and has squared norm at most three. The dominant
weights in this range are checked from the inverse simple-root
Gram using integer simple-root pairings in 0..2; the only nonzero
orbits are 56 weights of squared norm 3/2 and 126 roots of squared
norm 2. A low vertex has at most 20 high neighbors: its triangle
count obeys 2t=173−l_low by the same diagonal cubic identity,
so l_low is odd and at least one. Retain only projections that
pair 0/1 with every selected high row and have at most 20
pairings equal to one. In the seven representatives the retained
weights pair 1/2 with c, and the retained roots pair 1.

The residual of a weight projection has squared norm 3/2.
Pairwise dots between residuals of distinct vertices with the
same projection are at most −1/2, because the total dot is 0
or 1. Four copies would have residual sum of norm zero,
since its squared norm is at most 4·(3/2)−12·(1/2)=0.
Yet the residual of w pairs 1−1/2=1/2 with every copy,
contradiction. Thus weights repeat at most three times.
For root projections, the residual vectors have norm 1, and
two copies have antipodal residual vectors; thus the cap is two.

## Exact constraints and contradiction

The sum of all low projections is 24c minus the sum of the selected
high rows; all high rows outside the component project to zero.
Zero projections can be ignored in this equality. The verifier
enumerates every population at the stated caps matching this
vector equation using integer meet-in-the-middle.

If a root projection has two copies, their residual vectors are
opposite. For another occupied projection, the mean full dot to
the two copies is the projected dot. The latter is integral because
a root pairs integrally with every dual-lattice vector, so both
full dots in {0,1} require projected dot 0 or 1. Applying this
filter leaves one population in each of two orbits and none in the
other five.

In both populations the verifier locates two distinct weight
projections of multiplicity three that pair to at most −1/2.
Each set of three residual vectors has squared sum at most
3·(3/2)−6·(1/2)=3/2. But all nine full cross dots are nonnegative,
so each residual cross dot is at least 1/2. This forces the two
residual sums to pair at least 9/2, contradicting their Cauchy–
Schwarz bound of 3/2. Therefore no populations and no E7
component are possible.

## Eliminating the remaining E8 root center

The preceding reduction leaves only ||c||²=2; normalize this root
to e_1+e_2. The 56 high-slice roots pair as {r,c−r}, with dot −1
inside each pair, so the m high rows occupy exactly m of 28 pairs.
Any low row's projection onto the full E8 span is zero or a root
of squared norm 2 (integral pairings, unimodularity, evenness and
norm squared at most 3). A root projection pairing positively
with c is either a member of the 56-root slice (weight 1) or c
itself (weight 2), by integral pairing and Cauchy–Schwarz.

A low projection from a slice pair already occupied by a high
row is impossible: it would pair with that high row at either
2 or −1, neither allowed. For an unoccupied pair at most two
low rows in total have those projections. Each projection has
at most two copies by the antipodal unit-residual argument. If
one member has two copies and the other member occurs, the
two full pairings to that other row sum to 2·(−1)=−2,
contradicting nonnegativity. This bounds the total positive
weight from slice roots by 2(28−m). The projection c itself
has at most two copies, contributing at most 4.

Consequently the low rows contribute at most 2(28−m)+4
to the center moment, while the frame sum requires exactly
24||c||²−m=48−m. Therefore m≤12, contrary to internal
minimum degree 12 in a simple graph, which requires m≥13.
This removes full E8. Since E6 and cocktail attachments were
already excluded, only ordinary line graphs remain.

## The degree-29/30 spectrum has no exceptional component either

For the remaining 29/30 case the positive roots are 4, 24, 32,
the degree-30 class has 80 vertices and H=32I−L has low squared
norm 3, high squared norm 2 and normalized center w of squared
norm 6. The diagonal cubic L³−60L²+992L−3072I+16J=0 gives
2t=604−l at a high vertex, so l is even. The Gram
B=L²−56L+768I−4J has low/high squared norms 10 and 14
and LB=4B. The high neighbor deficits sum to 56 and a low
neighbor costs at least 14−floor(√140)=3. Hence l≤18 and
the high-induced graph again has even internal degrees at
least 12.

The center excess is at most 6−80/32=7/2 and the trace bound
gives m≤floor(34r/4) in root rank r. For E6 and E7 these
give smaller center cutoffs than the earlier 21/22 scan, so
only the E7 minuscule center can pass the 12-core condition.
For E8 this gives ||c||²≤7/2+68/32<6, so only norms squared
2 and 4 can occur. The norm-4 slice has empty 12-cores,
and the norm-2 pair budget rules it out even more strongly:
the required center moment is now 64−m instead of 48−m.

For E7 the seven support representatives are unchanged. The
script also checks the full set of compatible low projections
without the 20-neighbor cutoff. If p=27−m is the count of
omitted roots in the slice, these projections are p weights
of center pairing 1/2, p roots of pairing 1, and c itself
of pairing 3/2. Each root projection has at most two
copies and each weight has at most three: for c the same
four-copy argument works because its residual pairs with
w−c by 1−3/2=−1/2, also nonzero. The total center
contribution is thus at most (7p+9)/2, whereas the required
weight is 32·(3/2)−m=21+p. All seven representatives have
p≤6, so these inequalities are incompatible. No exceptional
component remains for the 29/30 candidate either. Here this
argument still allows generalized line-graph cocktail attachments.
