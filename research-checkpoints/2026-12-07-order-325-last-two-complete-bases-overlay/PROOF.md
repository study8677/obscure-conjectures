# Exclusion of two complete K2,8 bases with four 13-edge stars

Use the [two complete bases census](../2026-12-07-order-325-two-complete-bases-with-stars/PROOF.md).
In the order-325 degree-36/37 row it leaves only the packing
with two complete K2,8 bases and four 13-edge stars within
that family. We now exclude it.

Label the two complete bases separately. The exact checker
uses the same rational projection-type enumeration and
common-direction moment bounds as the earlier census,
retaining the possible slot patterns for each type.
The two complete bases keep independent coordinates even
when a low has equal markings on them. For the four stars
enumerate every relative alignment when comparing two low
types. Inside each base, the projected dot between two
marked subsets of sizes s,t is u−st/(i+j) for overlap u
on a common side, and st/(i+j) for opposite sides.
Here i,j are the base side sizes. Sum all component
contributions and compare against the bit values using
the [outside residual dot interval](../2026-12-07-order-325-last-two-complete-base-star-overlays/PROOF.md).
This retains a necessary superset of possible full dots.

Two types with no possible bit cannot coexist at distinct
lows. If a type cannot coexist with itself it has frequency
at most one. Once a type is declared present, a low of that
type has low degree 36 minus its high-neighbor count.
This number must be at most the number of other lows of
types that can pair to one, and at least the number of
other lows of types that must pair to one. Remove the chosen
low from either count when the set includes its own type.

The certificate splits on two conflicts and one presence
condition. In each of four leaves it gives an integer
weight vector nonpositive on all remaining types and
strictly positive on the required totals, including any
activated degree constraints. The exact checker verifies
the splits, finds the allowable pair bits, and checks
all four weights with rational arithmetic. Thus the sole
residual overlay is impossible, and the previously listed
155-profile family is fully excluded. Other high-component
families remain outside this claim.
