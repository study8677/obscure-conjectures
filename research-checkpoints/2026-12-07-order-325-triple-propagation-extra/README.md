# Order 325: one further profile excluded by triple propagation

The degree-36/37 row profile `4,19,22,23,23,23` is excluded:
K₃,₉, S₁₁, C₅, and three C₆. This brings the remaining count in
the one-nonstar-complete-base mixture from 26 to 25. It does not
settle the spectral row or the conjecture.

The [previous exact replay](../2026-12-07-order-325-residual-three-vector-obstruction/PROOF.md)
certifies that certain multisets of three low types cannot occur.
If the forbidden triple uses type j with multiplicity m, and the
lower bounds on every other type already meet their required
multiplicities, then n_j≤m−1. If all multiplicities are already
met, that branch is impossible. Repeating these updates together
with the existing single/pair rules preserves every feasible type
vector. Prior zero and positive type certificates are replayed
before the new updates are used. The 13 additional probes and the
final contradiction use four rational dual, five row-lattice, and
five propagated-bound certificates.

    python3 scripts/check.py

Run within this GitHub progress-branch checkout. The standard-library
script replays the preceding results and the JSON certificate.
