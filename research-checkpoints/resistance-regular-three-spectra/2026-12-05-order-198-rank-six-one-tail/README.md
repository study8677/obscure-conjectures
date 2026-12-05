# Closing the one-low first-product-1 partition

This covers the remaining (1,1,1) prefix for one-low bases of the
[corrected order-198 rank-six enumeration](../2026-12-05-order-198-rank-six-canonical/).
Of 164,980 bases, the capped-projection certificates eliminate 164,553.
All 427 others violate the exact nonnegative frame moment equations.
For a codeword w with multiplicity m, these equations require the sum
of m times w to be zero and the sum of m times w w^T to be 120 times
the basis Gram matrix. The two type populations are 90 and 108.
Subtract the required one copy of the low basis vector and three
copies of each high basis vector before applying nonnegativity.
Each signed integer witness makes all variable coefficients
nonnegative and the right-hand side strictly negative.

Run `bash replay.sh` using C++17, Python 3, zstd and standard shell
tools. Only integer arithmetic is used to check the witnesses.
Together with the corrected replay, this exhausts first products
at least 1 (both basis types), not first products 0 or -1. The
198-vertex spectrum itself remains open.
