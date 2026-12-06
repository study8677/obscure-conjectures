# Simultaneous group constraints exclude cut 1984

Use the [integer spectral screen and third moment](../2026-12-06-order-294-25-26-cut-1984/PROOF.md), with the same degree groups, vectors w and z, cut C, and energy numerator z₇. At C=1984 these separate tests leave 62 of 79,684 histogram pairs. The following stronger test imposes their simultaneous compatibility through shared edge-count variables.

For each unordered pair of degree groups, including pairs within a group, use a nonnegative variable for the number of edges. Upper-bound it by the number of potential simple edges. At every group impose its exact incidences separately to the high and low sides; an edge internal to the group counts twice. Also impose the exact weighted edge sum for z from the third moment, using one coefficient z_i z_j per group pair. The arithmetic checks confirm its required doubled value is even wherever this system is used.

The sum of the odd-coordinates a_i over a group is affine in these counts, by the neighbor-degree formula in the preceding proof. For group size m let B=(Σ a_i−m)/2 be the sum of its integer b coordinates. Its contribution to ||7w||² is at least the discrete balanced-entry function F_m(B), whose values at m·u are m(14u+8)² and which is linear between those knots. This is a convex piecewise-linear function. For every integer u between the floors of the earlier group bounds for B/m, add its affine lower support
`T ≥ m(14u+8)² + (B−mu)((14u+22)²−(14u+8)²)`
to a new nonnegative variable T for that group. The range of u covers every possible B. Impose ΣT≤882z₇. All these constraints are necessary even if edge counts are relaxed to real numbers.

Each of the 62 systems has an integer separating form: multipliers are unrestricted on equality rows, nonnegative on upper-bound rows, nonnegative on every variable column after taking their weighted sum, and strictly negative on their combined right side. The replay regenerates the systems and checks all these signs exactly. Hence C=1984 is impossible; the mixed cut is even and now at most 1982. This is not a closure of the spectrum.
