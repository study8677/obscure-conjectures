# Exact low-degree tests exclude the last two overlays

Use the [one complete bipartite base census](../2026-12-07-order-325-one-complete-base-with-stars/PROOF.md).
With the separate K5,9 elimination, only K3,9 + S7 + S11 +
3 S13 and K4,8 + 4 S13 remained in that family. This note
excludes both in the order-325 degree-36/37 row.

## Pair conditions and degree tests

Enumerate low projection types and common-direction
moments exactly as in the previous census, retaining the
actual component-layout patterns for each resulting feature
vector. For two low types, test every relative alignment
of equal star components. In a component with i+j sites,
marked counts a,b on a common side of size n give dot
t−ab/(i+j), where max(0,a+b−n)≤t≤min(a,b). Opposite
sides give ab/(i+j). The choices in different components
are independent for this necessary test. Add their dots,
then remove the common direction from both residuals and
apply Cauchy–Schwarz, as in the
[pairwise mixed packing test](../2026-12-07-order-325-mixed-low-pair-compatibility/PROOF.md).
For each pair of types this gives a superset of their possible
full adjacency bits. If neither bit is possible, the types
cannot coexist at two distinct lows. In particular a type
incompatible with itself has frequency at most one.

For a type i with positive frequency, take one actual low
of that type. Its low degree is 36−k_i, where k_i is its
high-neighbor count. Write P_i for the types that can give
bit one against i, and F_i for those for which only bit one
is allowed. Then the frequency of types in P_i, minus one
if it includes i, is at least 36−k_i. The frequency in
F_i, minus one if it includes i, is at most 36−k_i. The
subtraction removes the chosen vertex itself. These bounds
are imposed only after the tree establishes positive
frequency of i. All pair flags and k_i are recomputed from
the finite types with rational arithmetic.

## Exact branch replay

The certificate splits by incompatible distinct types
(drop one or the other), and by presence of a single
type (zero versus at least one). The latter activates
the two degree bounds. These splits cover all actual
frequency vectors. At each leaf the checker tests an
integer weight vector that is nonpositive on all remaining
types and strictly positive on the exact necessary totals,
with nonnegative coefficients on lower-bound terms.
The K3,9 overlay closes with 13 exact leaves; the K4,8
overlay closes with eight. This finishes the 69-profile
family from the previous census. It makes no claim about
high graphs from other families or the whole order-325 row.
