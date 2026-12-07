# Order 324, degree 41/43: first six-side host screen

The weight, parity, incidence, and exact dual screens reduce the smaller-side-six family to 21 parity-tagged cases at level 9, 1,892 at level 10, and 31 at level 11. These are necessary profiles only; the host family and spectral row remain open.

From the repository root, with Python 3 and g++:

    PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-324-41-43-six-side-first-screen/scripts/check.py

The Python verifier checks the integer duals using exact fractions; it does not require the solver used to discover them. See [proof](PROOF.md) and [certificates](certificates/).
