# Order 320: seven more spectra excluded (13 remain)

[Proof](PROOF.md). The earlier E7-only reduction for degrees 17/18 is now closed by exact finite root-slice exhaustion. The consecutive lower bound remains 320.

Run `bash replay.sh` with Python 3 and a C++17 compiler. The generator enumerates 26 E7 center directions and all corresponding root slices. Two exact searches check that no slice contains a subset with the required size, pairings, degrees and codegrees, then compare against the [recorded transcript](certificates/replay.txt). Both searches share the exact root-slice generator and do not independently prove the graph-to-root reduction.
