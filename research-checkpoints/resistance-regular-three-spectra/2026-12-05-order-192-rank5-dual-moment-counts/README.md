# Integral dual moment counts for the remaining order-192 case

The [proof](PROOF.md) adds an exact population test for integral
dual directions. It distinguishes unit from nonunit squared norms,
uses both the zero sum and the tight-frame squared moment, and
checks the integer capacities of the low and high profiles. It does
not turn a surviving basis into a realization.

| Low basis rows | First pairing | Earlier short-screen survivors | Excluded here | Still surviving this test |
|---:|---:|---:|---:|---:|
| 1 | 1 | 23,943 | 17,673 | 6,270 |
| 0 | −1 | 8,495 | 4,821 | 3,674 |

These counts are relative to the earlier short screens, not claims
that every excluded row was previously uncertified by another method.
Neither full first-pairing partition is closed by this checkpoint.

Run `bash replay.sh` from a complete checkout. It regenerates
both sets, checks every exact moment-screen decision against the
attached ledgers, and independently checks 24 fixed decisions
(both excluded and retained) using the separate Python implementation.
Requires C++17, Python 3, zstd, sha256sum and ordinary shell tools.
No numerical solver is used in replay.
