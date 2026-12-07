# Order 324, degree 23/25: sparse four-site-side shapes

Enumerates connected ordinary bipartite host shapes with a four-site smaller side and at most 14 edges in excess of the larger side's size. It tests the exact spectral mode, weighted degree cap, and local leaf constraints. It neither treats larger excesses nor resolves the full spectral row.

Run `python3 -BS scripts/check.py` from this directory with Python 3.10+ and a C++17 `g++` supporting 128-bit integers. It replays the earlier checkpoints and independently checks the census in [certificates/census.json](certificates/census.json). See [PROOF.md](PROOF.md).
