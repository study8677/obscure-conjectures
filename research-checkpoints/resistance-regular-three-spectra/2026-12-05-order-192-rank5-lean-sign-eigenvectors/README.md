# Lean 4 sign-class and plateau neighbor bounds

This checks a further component of the [dual moment
screen](../2026-12-05-order-192-rank5-dual-moment-counts)
and [sign-class bound](../2026-12-05-order-192-rank5-dual-sign-class).
The file proves bounds on sums of integer labels of neighbor lists,
then derives sign and extreme class size bounds given a finite
vertex list, an adjacency predicate, and the relevant eigenvector
equations. It also proves the opposite-extreme contradiction for
a degree-21 plateau vertex. The forced-adjacency step is
formalized as an arithmetic consequence of the given Gram
row formula with nonnegative common-neighbor counts.

The spectrum, the origin of the eigenvector and the Gram
row formula are still explicit premises. This is a
standalone proof component, not a whole conjecture proof.

Run `bash replay.sh` with Lean 4.36.0 and Python 3 available.
It checks the file without Mathlib, treats warnings as errors
and recursively audits every local declaration against the
three standard permitted axioms. The separate Python program
exhaustively checks all five-label count tuples for list lengths
through 22 and checks the finite common-neighbor arithmetic
for counts through 22 and corrections through 4.
