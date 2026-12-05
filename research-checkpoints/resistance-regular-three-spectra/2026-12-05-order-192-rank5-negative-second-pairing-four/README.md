# Two complete subpartitions at second pairing 4

In the last order-192 spectrum, this closes both subpartitions
with one low basis row, second pairing 4, and negative first
pairing −1 or −2:

| First pairing | Generated bases | Survivors after all exact screens | Rational certificates |
|---:|---:|---:|---:|
| −1 | 1,921 | 6 | 6 |
| −2 | 1,804 | 37 | 37 |

The generator also gives zero bases in the 12 cases listed in the
attached `EMPTY` ledger: no low basis row, first pairing −6
through −3 and second pairing 6 or 7; or one low basis row,
first pairing −4 through −1 and second pairing 5.
These are subpartitions, not claims about the whole negative
first-pairing partitions.

Run `bash replay.sh` from a complete checkout. It regenerates
the scoped cohorts, reruns the previously published exact
screens, checks every recorded decision and all 43 rational
certificates, and rechecks the 12 empty cases. Requires C++17,
Python 3, patch, tar, zstd, sha256sum and shell tools.
