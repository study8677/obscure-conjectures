# Order 294: exact first screen at mixed cut 1952

Eight high histograms are allowed by rank packing, and only three survive the exact moment, lattice, and weighted-edge tests. 59,718 low histograms remain. See [proof](PROOF.md).

Run `./replay.sh` to regenerate the entire census (Python 3.10+, C++17, POSIX tools). To replay only the independent arithmetic verifier for the retained ledger, concatenate the sorted `certificates/rows-*.xzpart` files, pipe through `xz -dc`, and supply the path of the resulting plaintext file as the first argument. Its hash is checked before use.
