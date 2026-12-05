# Exclusion of eleven low neighbors

The [preceding checkpoint](../2026-12-05-order-210-final-spectrum-first-five-mixed-degrees/PROOF.md)
restricts the last order-210 spectrum to odd k≥11.
At k=11 a high has 17 high neighbors and 233 triangles,
and the combined mixed-edge and low-pair codegree bounds
force at least 84 edges among the high neighbors.
Generalized-line components at k=11 were already excluded.
The E7 opposite-pair bound is sixteen (and also bounds E6),
so any remaining k=11 case must be an exceptional E8 component.

Use the exact dominant E7 direction bound described in the
preceding checkpoints, with seventeen signed high roots and
at least 84 high-neighborhood edges. It gives 146 directions.
Enumerating the signed high-neighbor sums for those directions
gives 392,146 masks. Stabilizing root reflections partition
these into 13,648 orbits. The replay checks closure under the
generators and verifies raw and orbit counts for every direction.

A marked low projects to an E8 root from an unused opposite
pair and has unit-length residual. Products among residuals
are integers, so equal or opposite residuals form sign groups
orthogonal to one another. The checker chooses eleven low
projections and residual signs, enforcing exact local
codegree and triangle constraints. In particular the mixed
edge bound is c+2l≤165, where c is the total low mask size
and l is the number of low edges; the selected low-pair
codegree capacity is 8·C(11,2)+3l after counting the common
mark. The signed-group search returns zero across all
13,648 representatives. Thus k is at least thirteen.
