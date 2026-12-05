# 2,188 more exact certificates at cut one, first pairing zero

This partial checkpoint checks a further 2,188 candidate bases
in the order-192 cut-one, first-pairing-zero partition. The
certificates identify original generator row indices and are
disjoint from the earlier numeric certificate batches for this
partition. This is not a full partition closure.

Run `bash replay.sh` in a complete checkout to regenerate the
cohort, select the exact indices, and verify the rational
certificates. Requires C++17, Python 3, zstd, sha256sum and ordinary
shell utilities; no numerical solver is used.
