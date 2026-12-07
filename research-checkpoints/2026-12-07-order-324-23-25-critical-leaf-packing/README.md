# Order 324, degree 23/25: local leaf packing

A gauge mark at a site of the critical degree needs a block of leaves. An inner-product obstruction constrains the overlap of these blocks. Applying the resulting condition to the previous 24,881 profiles leaves 18,747. This is not a solution of the spectral row.

Run `python3 -BS scripts/check.py` with Python 3.10+ and C++17 `g++`. The checker replays the preceding census, then applies the leaf-packing bound by exact shape for two- and three-site smaller sides, and by an edge bound for larger sides. See [PROOF.md](PROOF.md).
