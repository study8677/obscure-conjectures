# Order 324, degree 23/25: nonstar site degree at most 16

A frame contrast shows that two neighbors of a degree-17 site can be positively marked together at most once. This cuts the maximum possible triangle count and forces every neighbor of such a site to be a leaf. The resulting cap excludes 1,586 additional profiles, including all remaining seven-site smaller sides.

Run `python3 -BS scripts/check.py` with Python 3.10+ and C++17 `g++`. See [PROOF.md](PROOF.md) and [the certificate](certificates/census.json).
