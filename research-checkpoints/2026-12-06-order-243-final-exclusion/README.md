# Order 243: final exclusion

Exact finite progress on connected nonregular resistance-regular graphs with exactly three distinct nonzero Laplacian eigenvalues. All 243-vertex candidates are excluded.

Run `bash replay.sh` with Python 3, a C++17 compiler, gzip, and xz. It regenerates the final row's Gram bases and checks every remaining basis with the archived, ordered integer certificates. To additionally verify the 46-row roster ledger from a checkout of the research branch, run `python3 -I scripts/coverage.py .. | diff - certificates/coverage.txt`. The mathematical reductions and earlier checkpoint links are in [PROOF.md](PROOF.md).
