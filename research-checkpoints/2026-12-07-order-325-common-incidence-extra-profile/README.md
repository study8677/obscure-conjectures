# Order 325: one more common-incidence exclusion

The degree-36/37 row profile `1,19,20,20,20,21,22`, comprising K₂,₈,
S₁₁, three S₁₃, C₄ and C₅, is excluded by the same
[common-high incidence and integer residue argument](../2026-12-07-order-325-common-high-incidence-exclusion/PROOF.md).
The separate exact tree uses 11 covering splits, 11 rational dual leaves,
and one residue leaf. This reduces the residual count in this one mixed
component family from 29 to 28; it is not a full row exclusion.

    python3 scripts/check.py

This script replays the prior batch and then checks the additional
JSON tree with the same standard-library-only arithmetic verifier.
