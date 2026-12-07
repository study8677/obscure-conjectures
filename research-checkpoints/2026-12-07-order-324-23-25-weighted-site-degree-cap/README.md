# Order 324, degree 23/25: weighted site-degree cap

A low vertex cannot be adjacent to eleven highs that form a clique. This gives a degree restriction for every ordinary bipartite host of size at least 20, and further eliminates profiles of the largest such host. This is not a resolution of the full spectral row.

From this directory run `python3 -BS scripts/check.py` with Python 3 and a C++17 compiler named `g++`. The checker replays the largest-host census, then tests the exact three-site-side inertia and edge-count bounds for larger smaller-side sizes. See [the proof](PROOF.md) and [the counts](certificates/census.json).
