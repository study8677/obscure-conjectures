# Complete exclusion: order 192, all-high first pairing −6

The last order-192 spectrum allows rank-five all-high bases in the
first-pairing −6 partition. Within this partition the next pairing
is an integer between −6 and 7. The lower bound follows from the
generator's nondecreasing first-row pairings for the same color;
the upper bound follows from strict Cauchy–Schwarz for independent
vectors of squared norm 8.

| Second pairings | Retained by the initial exact screen | Excluded by integer moments |
|---|---:|---:|
| −6 through −3 | 72,582 | 72,582 |
| −2 through 7 | 13,395 | 13,395 |

The two intervals are disjoint and cover the entire partition.
The remaining 85,977 initial-screen survivors all fail the exact
moment screen; no linear programming is needed. This does not
close any other first-pairing partition or the last spectrum itself.

Run `bash replay.sh` from a complete checkout with C++17, Python 3,
zstd and standard shell tools. It uses the
[exact projected-interval generator](../2026-12-05-order-192-rank5-gram-prefix-intervals)
and the original exact initial filter and moment test. For each
bounded interval, it checks the hash of the complete retained row
stream, then the original row IDs and every decision against the
attached ledgers. IDs are local to each interval. In the left slice
they also coincide with the original whole-loop IDs, because this
is the initial interval in its natural enumeration order.
