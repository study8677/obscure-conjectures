# Order 324, degree 23/25: refined four-site shapes

Tests every remaining four-site-side profile using actual neighbor-mask counts, refined edge and mark checks, and exact inertia. Forty-nine profiles fail for every compatible shape.

Run `python3 -BS scripts/check.py` with Python 3.10+ and C++17 `g++` with 128-bit integer support. Add `--check-input` to replay the pinned input. See [PROOF.md](PROOF.md).
