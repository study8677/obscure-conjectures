# Order 325: seven incompatible required types

Profile `1,20,20,21,22,23,23` in the degree-36/37 order-325 row
must contain a vertex of each of types 4, 6, 11, 15, 28, 36 and 40.
These presences follow from the preceding
[anchored and fixed-dot checkpoints](../2026-12-07-order-325-fixed-dot-gram-filter/PROOF.md).
One representative of each would give a positive semidefinite residual
Gram matrix with prescribed diagonal and admissible pair-dot sets.
Even with the original, broader pair-dot sets, the
[exact search](../2026-12-07-order-325-anchored-residual-gram/PROOF.md)
exhausts all possibilities in 121 visited prefixes and finds none.

This excludes the whole profile and leaves 20 profiles in this mixed
component family, not in the entire spectral row.

    python3 scripts/check.py

Run within the progress branch. The standard-library verifier replays
the necessary presences and verifies the small JSON certificate.
