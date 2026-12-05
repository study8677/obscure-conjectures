# All-high order-198 rank-six bases excluded

This covers all-high bases whose minimum pair product is -1, for the
degree-15/16 spectrum with Laplacian roots 3, 11, 18.
The corrected canonical Gram generator yields 3,982,496 bases over
21 prefixes. The exact capped-projection checks leave 740 bases;
the remaining frame moment, neighborhood and branching checks exclude
all 740. Integer branching uses the all-products floor -1, at least
three copies of each present high profile, integral populations, and
the individual frame caps 120/5 and 120/2 for high and low types.
Every terminal contradiction is checked by exact arithmetic. The
compact ledger stores the full witness direction and threshold for
each projection, in implicit row order.

Run `bash replay.sh` with C++17, Python 3, zstd and standard shell
tools. Set `JOBS` to control parallel replay. The scripts use the
[corrected basis generator](../2026-12-05-order-198-rank-six-canonical/)
and the earlier [integer frame-certificate checker](../2026-12-05-integral-audit-through149/).
Together with the already verified positive and zero first products,
this excludes all bases consisting exclusively of high vectors.
One-low bases with first product -1 or 0 are outside this checkpoint.
The order-198 spectrum remains open.
