# Order 324, degree 23/25: complete four-site-side shape census

After the degree-nine rank screen, test all remaining profiles with a four-site smaller side by exact connected bipartite shape enumeration, including large excesses. A separate extension of the rank bound also tests smaller-side sizes nine through eleven. These are exclusions of necessary profiles, not a resolution of the spectral row.

Run `python3 -BS scripts/check.py` with Python 3.10+ and C++17 `g++` supporting 128-bit integers. It reconstructs the preceding census; the search can take several minutes. See [PROOF.md](PROOF.md) and [the census](certificates/census.json).
