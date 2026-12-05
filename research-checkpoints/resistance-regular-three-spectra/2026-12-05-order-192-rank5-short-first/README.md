# Last order-192 spectrum: exact short-dual screening of one partition

This is a partial check for the degree-21/22 candidate with multiplicity
five at eigenvalue 4 (84 degree-21, 108 degree-22 vertices).
This specific generator partition has one low basis row and
first off-diagonal pairing −5. It contains 703,901 raw bases.
After exact directional caps retain 695,410, the
[14/15 short-dual obstruction](../2026-12-05-order-192-strong-short-dual)
and essential population caps eliminate 633,590 more. This
leaves 61,820 bases in this partition and does not check the
other generator partitions or exclude the full spectrum.

Run `bash replay.sh` in the full repository checkout. It
recreates the entire specified generator partition, verifies all
directional-cap proof rows, then compares every short-dual
decision against the supplied compact certificate archive.
The replay requires C++17, zstd, tar and sha256sum. It never
calls a numerical solver.

## Exact group and capacity checks

In the even Gram lattice, a candidate pairing code v is the class
(operatorname{adj}(G)vmod D), with basis Gram G and D=det(G).
The checker starts from the zero subgroup and adjoins every
compatible candidate class, using integer dot products and exact
modular addition. Every resulting group size squared must divide D
by integral determinant and the index formula. Every actual group
extends to one of the maximal groups visited.

For any candidate direction v of squared norm q, the basis rows
already use directional energy (sum_i v_i^2). The cap for
additional rows with that code is
(lfloor(240q-sum_i v_i^2)/q^2
floor).
A negative budget itself contradicts the frame, even if this
direction is not realized as a row, since the frame inequality
holds in every direction. A nonmandatory profile with zero
additional capacity is omitted as a generator. Mandatory basis
rows remain present even when no additional copies are possible.

For each maximal group the checker enumerates its integral
dual directions of norm squared below 14/15, using only
integer Cauchy bounds and adjugate products. Any high code
with evaluation of magnitude two along a short dual direction
is forbidden. If it is mandatory the entire group fails.
Otherwise sum the remaining capacity separately for low and
high codes. An insufficient sum on either side excludes the
group. A basis is marked CLOSED only if every maximal group
is excluded. KEEP means no contradiction was certified by
these tests, not that a graph exists.
