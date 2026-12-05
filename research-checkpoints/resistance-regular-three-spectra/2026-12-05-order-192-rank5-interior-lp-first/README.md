# Exact exclusion of 1,500 survivors in the first-pairing-two partition

For the last order-192 spectrum, this covers part of the partition
with one low basis row and first pairing 2. The
[prior short-dual screen](../2026-12-05-order-192-rank5-interior-screens)
left 6,203 candidates. Exact rational certificates here exclude
1,500 more, specifically survivor positions 1–750 and 1,501–2,250
in the deterministic output, with one-based indexing.
The other 4,703 survivors are not decided by this checkpoint.

From a complete checkout, run `bash replay.sh`. The script
regenerates the original 113,988 bases and short-screen survivors,
selects precisely the certified ranges and verifies all attached
certificates without a numerical solver. It requires C++17,
Python 3, zstd, tar, sha256sum and ordinary shell utilities.
