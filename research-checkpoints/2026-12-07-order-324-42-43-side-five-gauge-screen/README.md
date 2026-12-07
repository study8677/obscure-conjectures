# Order 324, degree 42/43: five-side gauge screen

For the bipartite host with smaller side five, four host triples remain if a low has three marks, and six (host, degree level) cases remain if every low has at most two marks. The new screen removes all remaining at-most-two-mark cases with larger side 27 or 29. These necessary conditions do not exclude the spectral row.

From the repository root run:

    PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-324-42-43-side-five-gauge-screen/scripts/check.py

The standard-library replay recomputes the earlier host budget, the exact mark bounds and the finite clique-size screen documented in [PROOF.md](PROOF.md). See the [fixtures and output](certificates/). No Lean or independent Codex review is claimed.
