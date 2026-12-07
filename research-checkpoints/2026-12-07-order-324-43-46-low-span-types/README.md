# Low-degree types in the order-324 43/46 rank-five row

Conditional restriction only. If the low-degree vectors span a subspace of dimension 1, 2, or 3, their distinct types are bounded by 1, 3, or 9, respectively. This does not rule out the row or any possible low-span dimension. Dimensions 4 and 5 are not studied here.

Run `bash replay.sh` using Lean 4.36.0 and Python 3. The Lean kernel proves the finite compatibility bounds without Mathlib; Python independently enumerates the 23 admissible rank-three basis triples and their compatible supports. The [proof of the reduction](PROOF.md) connects the finite tests to the Gram vectors.
