# Order 324, degree 41/43: local hub deficits

A tighter one-neighborhood Schur bound rules out 57 additional parity-tagged six-side level-ten profiles. This reduces the family from 921 to 864 necessary profiles, not a spectral-row exclusion.

From the repository root, with Python 3 and g++ for the preceding replay:

    PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-324-41-43-six-side-local-deficits/scripts/check.py

[Proof](PROOF.md) · [Exact certificate and replay](certificates/). The verifier reconstructs the 921-profile input, checks all 7,150 degree sequences of the 57 affected profiles, and uses no numerical solver.
