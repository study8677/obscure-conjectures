# Lean 4 arithmetic for the order-192 dual moment screen

This independently checks the **integer arithmetic layer** used by
the [dual population proof](../2026-12-05-order-192-rank5-dual-moment-counts),
the [capacity refinement](../2026-12-05-order-192-rank5-dual-moment-capacity)
and the [sign-class screen](../2026-12-05-order-192-rank5-dual-sign-class).
It formalizes the population equations and their ranges, opposing
extreme count contradiction given the graph-derived inequalities,
color-capacity intervals, and the arithmetic step in the sign-class
size bound.

This is neither a formalization of the underlying graph-theoretic
premises nor a formal closure of a spectrum or conjecture. It
checks arithmetic consequences of those explicitly stated premises.

Run `bash replay.sh` with Lean 4.36.0 and Python 3 available.
Set `LEAN` to an absolute path if necessary. The file has no
Mathlib dependency and is compiled with warnings treated as errors.
Its final command recursively audits all declarations introduced
by the file (not just named theorems), permitting only `propext`,
`Classical.choice` and `Quot.sound`. The independent Python
script exhausts the two fixed-size population systems and
checks 1,000 deterministic finite interval fixtures.
