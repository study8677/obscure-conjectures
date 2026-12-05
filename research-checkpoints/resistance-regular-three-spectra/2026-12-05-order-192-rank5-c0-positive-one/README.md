# Cut-zero first pairing one

For the remaining order-192 spectrum, the partition with zero low rows
in the selected basis and first pairing 1 has 31,401 generated bases.
The exact conditional short-dual exclusion closes 30,547 of these.
The attached exact lattice-group frame certificates close all 854
remaining bases. The result covers this partition only.

Run `bash replay.sh` from a complete checkout. It regenerates this
partition and replays the exclusion using the [earlier shared
checker](../2026-12-05-order-192-rank5-small-partitions). It requires
C++17, Python 3, zstd, tar and sha256sum; no floating-point solver is
used in replay.
