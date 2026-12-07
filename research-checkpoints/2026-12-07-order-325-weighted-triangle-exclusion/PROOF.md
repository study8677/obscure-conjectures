# Weighted triangle exclusion of the K₂,₈ / S₉ / 3 S₁₃ / C₄ / C₆ profile

This uses the same low-type model, exact Gram-bit test, linear frame
bounds, and degree/triangle identities as the
[preceding pair/degree/triangle checkpoint](../2026-12-07-order-325-mixed-pair-degree-triangle-exclusions/PROOF.md).
The target tuple is `1,18,20,20,20,21,23` in the degree-36/37
order-325 row. The result concerns this component profile only.

## Weighted neighbor capacity

For a low of positive type i, put k = k_i for its number of high
neighbors, d = 36−k for its number of low neighbors, and H_i for the
largest possible number of edges among its high neighbors. Put
B_i = (684+k)/2 − H_i − C(d,2). There must be at least B_i triangles
using one high and one other low. For a possible low edge from type i
to type j let U_ij be the upper bound on the two lows' number of common
high neighbors; assign 0 to impossible edges.

For an integer threshold t ≥ 0 define z_j = max(0,U_ij−t).
Each actual low neighbor of type j contributes at most t+z_j,
so the total contribution is at most d t + ∑_j z_j n_j − z_i:
there are d actual neighbors and the chosen low cannot be a neighbor
of itself. Thus

    ∑_j z_j n_j ≥ B_i − d t + z_i

whenever n_i > 0. The checker uses threshold 0 and each distinct
upper bound in the row, ignoring inequalities with nonpositive
right-hand side. These are necessary conditions, not an assumption
that the component layouts are jointly realizable.

## Bounds and exact replay

At a node, start from its integer lower and upper bounds. Repeatedly
set the upper bound of an active type i to 0 if any of these hold:

1. Some other type has positive lower bound and neither low Gram bit
   is possible between its type and i.
2. The sum of upper bounds over possible neighbor types, omitting one
   vertex precisely when i itself is included, is below d.
3. Other types that must be neighbors already have lower-bound sum
   greater than d.
4. An activated weighted row for i cannot reach its right-hand side
   even when all counts equal their current upper bounds (all row
   coefficients are nonnegative).

Each update is justified by the contradiction obtained if i were
present. In particular no feasible type vector is lost by iterating
these updates. The remaining branch rules are zero/positive or
integer splits, with the existing pair exclusions on positive
branches when indicated. This tree has 704 splits and 705 rational
leaves. For each leaf, the integer weights have nonnegative entries
on lower-bound rows, satisfy w·a≤0 for every retained column a, and
satisfy w·b>0 for the required totals b. Any vector of nonnegative
frequencies satisfying the equality and lower-bound rows would
violate this strict inequality. The replay recomputes every row and
checks every witness exactly.

This excludes one of the 35 residual profiles, leaving 34 in the
one-complete-base/cocktail family. It does not exclude the degree
row or settle the conjecture.
