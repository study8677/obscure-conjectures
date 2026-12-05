# Another 750 exact exclusions at cut zero, first pairing zero

For the last order-192 spectrum, this is a second partial checkpoint
for the partition with no low basis row and first pairing 0.
It excludes survivor positions 1,501–2,250 (one-based) after the
short-dual filter. These are disjoint from the
[previous 830](../2026-12-05-order-192-rank5-c0-zero-lp-first).
Together, 1,580 of 2,792 short-filter survivors have been
excluded by these two exact certificate packages.

Run `bash replay.sh` in a complete checkout to regenerate the
candidate bases, recompute the exact filter, and verify all 750
rational certificates here. Requires C++17, Python 3, zstd, tar and
sha256sum. No numerical solver is used in replay.
