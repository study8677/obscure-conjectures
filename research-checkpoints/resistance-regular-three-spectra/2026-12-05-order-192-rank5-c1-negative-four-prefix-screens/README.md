# Rank-five order-192: cut 1, first pairing -4, prefix screens

Among the first 40,000 retained rows of this deterministic generator
partition (counting only rows that survived the initial exact screen),
the next four exact integer tests exclude 36,731. The
remaining 3,269 need further checks. This is a prefix,
not the full partition.

Run `bash replay.sh` from a complete checkout. It regenerates the
first 40,000 initial-screen survivors, checks the original row indices,
recomputes the four subsequent decisions and compares them with the
compressed ledgers. Requires C++17, Python 3, zstd and sha256sum.
