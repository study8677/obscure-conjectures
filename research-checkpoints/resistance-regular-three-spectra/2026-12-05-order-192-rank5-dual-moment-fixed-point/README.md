# Propagating several exact dual directions

In an integral covering group, all compatible [dual moment constraints](../2026-12-05-order-192-rank5-dual-moment-counts/PROOF.md)
apply to the same set of vertex profiles. Start by removing every
profile of magnitude two in a short nonunit direction. For each
unit direction, test the positive- and negative-extreme populations
using the remaining profiles. If only one sign is possible, remove
profiles that attain the opposite extreme. Repeat all tests until
no more profiles go. Removal only follows a necessary condition
for the actual set of rows, so it is sound across directions.
Reject if a mandatory profile disappears or if no population
pattern remains. This is a finite filter, not a realizability test.

| Low basis rows | First pairing | Previous moment survivors | Excluded here | Still surviving |
|---:|---:|---:|---:|---:|
| 1 | 1 | 6,270 | 1,263 | 5,007 |
| 0 | −1 | 3,674 | 564 | 3,110 |

Run `bash replay.sh` from a complete checkout. It regenerates
the earlier cohorts, checks both new full decision ledgers and
independently checks 24 fixed sample decisions using Python.
Requires C++17, Python 3, zstd, sha256sum and shell utilities.
