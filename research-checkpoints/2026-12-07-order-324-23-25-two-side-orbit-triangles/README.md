# Order 324, degree 23/25: concrete two-side triangle cuts

The small side has two sites, so each candidate host splits into finitely many concrete three-class bases. Exact low-gauge, class-contrast and high-triangle constraints reduce the 4,370 input two-side tuples to 652. Across all side sizes there remain 149,939 necessary tuples. The spectral row is open.

From the repository root, with Python 3 and g++ for the previous replays:

    PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-324-23-25-two-side-orbit-triangles/scripts/check.py

[Proof](PROOF.md) · [Census and replay](certificates/). The compressed duals are decoded and hash-checked; all inequalities are verified with exact rational arithmetic.
