# Order 294: first exact screen at mixed cut 1954

Only one high histogram remains after rank, moment, lattice, and weighted-edge screening. Its 4,731 low histograms have not yet been excluded. See [proof](PROOF.md).

Run `./replay.sh` (Python 3.10+, C++17 with pthreads, common POSIX utilities) to regenerate the certified ledger. For a fast verification of all stored rows, decompress `certificates/hist.raw.gz` and pass its plaintext path as the first argument; that mode does not independently prove completeness of the census.
