# Order 324, degree 23/25: neighbor-capacity screen

Tests the possible small-side degree partitions against restrictions on which degrees can be adjacent, and exact capacity bounds for their subsets. The screen leaves 5,305 of 6,410 profiles. The spectral row is not closed.

Run `python3 -BS scripts/check.py` here with Python 3.10+ and C++17 `g++` to verify the new screen over the frozen input census. For a full provenance replay, `python3 -BS scripts/check.py --check-input` first reconstructs that census from both upstream checkpoints. See [PROOF.md](PROOF.md) and [the certificate](certificates/census.json).
