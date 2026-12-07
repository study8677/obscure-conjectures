# Order 324, degree 23/25: largest bipartite host screen

Exact component packing, signed low-gauge tests, and safe-site triangle bounds restrict a largest ordinary bipartite high-component base to 20–64 sites, with smaller side at most 12. The replay leaves 159,156 necessary tuples \((a,b,p,N,k)\), not realizations. The full spectral row remains open.

From the repository root, with Python 3 and g++:

    PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-324-23-25-largest-host-screen/scripts/check.py

[Proof](PROOF.md) · [Census and replay](certificates/). The two sets of integer duals are split into Base64 parts; the verifier checks their decoded digests and exact rational inequalities. No numerical solver is used in the replay.
