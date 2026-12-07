# Order 324, degree 23/25: concrete three-site orbit checks

Tests concrete connected bipartite shapes for a three-site smaller side. Exact integer dual certificates rule out their low-vertex orbit distributions. This checkpoint does not assert that every tuple was explored, or that the spectral row is closed.

Run `python3 -BS scripts/check.py` with Python 3.10+ and C++17 `g++` for the predecessor census. The orbit verification itself is Python integer and rational arithmetic and does not require SciPy. See [PROOF.md](PROOF.md).
