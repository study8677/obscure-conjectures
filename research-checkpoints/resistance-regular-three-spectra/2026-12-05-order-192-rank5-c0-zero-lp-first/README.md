# 830 further exact exclusions in the cut-zero, first-pairing-zero partition

For the last order-192 spectrum, this covers part of the partition
with no low basis row and first pairing 0. The [short-dual screen](../2026-12-05-order-192-rank5-interior-screens)
left 2,792 of 120,680 candidates. The attached rational certificates
exclude 830 more: survivor positions 1–80 and 751–1,500 (one-based).
The other 1,962 survivors are not decided by this checkpoint.

Run `bash replay.sh` from a complete checkout. It regenerates the
bases and exact short-screen survivors, selects precisely the
certified ranges, and checks all certificates. It requires C++17,
Python 3, zstd, tar, sha256sum and ordinary shell utilities; no
numerical solver is needed for replay.
