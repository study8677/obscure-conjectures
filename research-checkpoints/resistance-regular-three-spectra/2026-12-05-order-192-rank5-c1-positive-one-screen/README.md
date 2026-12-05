# Exact screen for cut one, first pairing 1

Of the 489,283 bases with one low basis row and first pairing 1
in the last order-192 spectral case, the exact conditional short-dual
screen excludes 465,340 and leaves 23,943 at this stage. The attached
certificate records the survivors' zero-based generator indices.
The [earlier second-pairing-four closure](../2026-12-05-order-192-rank5-secondpair-103)
is a subpartition here, not a separate full partition. This
checkpoint does not exclude the entire first-pairing partition.

Run `bash replay.sh` from a complete checkout. It regenerates
all bases, reruns the exact filter, and checks the counts and
every survivor index. It requires C++17, zstd, sha256sum and
ordinary shell utilities; it does not use a numerical solver.
