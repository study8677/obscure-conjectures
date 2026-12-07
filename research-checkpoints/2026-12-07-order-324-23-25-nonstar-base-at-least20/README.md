# Order 324, degree 23/25: a nonstar bipartite base has at least 20 sites

The rank-15 ordinary nonbipartite cap improves to 72. A cost-sensitive \(E_7\) root-slice bound and exact rank/mode/cost packing then force a nonstar ordinary bipartite high-component base of size at least 20. This is a structural necessity, not a proof or disproof of the full graph conjecture.

From the repository root, using Python 3 and g++:

    PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-324-23-25-nonstar-base-at-least20/scripts/check.py

[Proof](PROOF.md) · [Census and replay output](certificates/). Python checks the exact root census and residual moments; C++ computes the integer packing lower bound.
