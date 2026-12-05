# 2,241 more exact certificates at cut one, first pairing zero

This partial checkpoint checks another 2,241 candidate bases
in the remaining order-192 cut-one, first-pairing-zero partition.
It uses original generator indices and is disjoint from the two
earlier exact batches for this partition. It does not close the
partition.

Run `bash replay.sh` in a complete checkout to regenerate the
cohort, select the exact indices, and verify the rational
certificates. Requires C++17, Python 3, zstd, sha256sum and ordinary
shell utilities; no numerical solver is used.
