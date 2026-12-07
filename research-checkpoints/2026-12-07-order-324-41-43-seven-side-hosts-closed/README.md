# Order 324, degree 41/43: seven-side host family excluded

A refined triangle bound limits the host degree of any smaller-side site adjacent to two safe larger-side sites. Exact parity and incidence arithmetic then exclude all 2,134 residual weighted-level-nine profiles for a host with smaller side seven. This excludes that host family, not the whole spectral row.

From the repository root, using Python 3 and g++:

    PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-324-41-43-seven-side-hosts-closed/scripts/check.py

The replay regenerates the preceding rounded-down outside-budget profiles, retains the exact earlier weight-nine survivors, and checks the new integer inequalities. See [proof](PROOF.md) and [certificate output](certificates/).
