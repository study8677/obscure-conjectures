# Order 324, degree 42/43: all larger-side-25 hosts excluded

Missing-edge parity rules out one host edge count and every negative low mark. A joint mark-count and Gram rank replay excludes the remaining three 25-site cases. Only the complete \(K_{5,23}\) weighted-level-14 case remains in the spectral row.

From the repository root, using Python 3 and a C++17 compiler (g++):

    PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-324-42-43-exclude-side-25/scripts/check.py

See [proof](PROOF.md) and [certificates](certificates/). The exact search uses integer operations, not a floating-point feasibility test. This is not a Lean or independently reviewed final result.
