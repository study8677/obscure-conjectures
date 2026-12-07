# Minimum-cost E8 sections with 20 or 21 highs

This checkpoint concerns two high-component sizes in the order-325
spectral rows, not the exclusion of either row. Use the
[24-high calculation](../2026-12-07-order-325-minimum-e8-order24-trace/PROOF.md)
for the doubled root coordinates, the affine deficit enumeration and
compressed-trace identity, and the
[22–23 calculation](../2026-12-07-order-325-minimum-e8-order22-23/PROOF.md)
for both switching-parity arguments.

In the 28 complementary pairs {r,p−r}, omit seven or eight pairs.
As before, 63 E8 root reflections stabilize p and act by explicit
permutations on the pairs. The checker enumerates all relevant
omissions and all the reported orbit sizes by direct reachability.

## 21 highs

The odd number of selected pairs forces the all-even orientation
up to simultaneous reversal, which fixes p and is an isometry.
Keep only representatives with minimum induced degree at least six.
The checker finds 801,504 omissions in twelve orbits. Five
representatives have rank seven and cannot give rank-eight E8.
Each of the remaining seven rank-eight representatives is ordinary:
the checker solves the 256 bit systems on an independent basis of
selected roots, keeps the unit projections pairing to 1/2 with p
and to bits on the whole selection, and finds eight orthonormal
ones. The selected roots have exactly two coordinates one and
the others zero in that basis. Thus no genuinely nonordinary
minimum-cost E8 section has 21 highs.

## 20 highs

An even number of selected pairs requires equal reference degree
parities before switching. The checker finds three such omission
orbits, with sizes 24,192, 945 and 22,680. For each, run the
affine calculation of the earlier checkpoint for q=y·y<2s with
s=p·y and q≤3. The only deficit with s in {1,2} is y=p. All
other deficits force every switch. After filtering out orientations
that fail even degrees or minimum degree six there are 72, 40 and
72 orientations, respectively, with a noncentral deficit. In
each such orientation the only noncentral deficit type is
(s,q)=(3/2,2), and there are eight such y. Their p−y are
orthonormal and give ordinary 0/1 coordinates of the selected
roots. The orbit checker and exact rational calculation replay
all these claims.

As in the 24-high calculation, each q=2 projection with s≠1 has
at most one lift, because opposite residual unit vectors cannot
have the same nonzero charge. Thus total deficit is at most ten
in general and at most two in a genuinely nonordinary section,
which admits only y=p. The compressed trace is at least 4M
minus that deficit: the high trace and the high contribution
to the p-dot sum cancel. The lower bounds on fractional middle
trace are 262/105 and 334/125 in the two rows, improving to
302/105 and 374/125 if genuinely nonordinary.
