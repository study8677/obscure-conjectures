# Revalidated integer spectra through order 143

Both corrected conservative enumerators identify six integral candidates
at orders 136–143. The individual [rank-one](RANK_ONE.txt),
[rank-two](RANK_TWO.txt) and [coupled](COUPLED.txt) ledgers account for
all six: three rank-one exclusions, two rank-two exclusions, and one
coupled rank-two exclusion. No rank-three or higher cases remain.

Together with the [audit through 135](../2026-12-05-integral-audit-through135)
and [quadratic-spectrum exclusion](../2026-12-05-rank-one-quadratic-closure),
the consecutive lower bound is now **144 vertices** for a connected
nonregular resistance-regular graph with exactly three distinct positive
Laplacian eigenvalues. This is not an existence result at 144.

Run `bash replay.sh` from a full branch checkout of the progress
branch. It regenerates the corrected integral roster in the two
enumerators and compares all exact screening ledgers with this package.
Dependencies: C++17, Python 3.9+ and standard shell tools. The
mathematical justification of the inherited tests is in the
[audit through 104](../2026-12-05-integral-audit-through104/PROOF.md)
and [audit through 87](../2026-12-05-integral-audit-through87/PROOF.md).
