# Additional constraints on the last order-200 rank-four spectrum

The exact ledger excludes 21 additional retained basis rows by
stronger neighbor-count bounds and complete compatibility-clique
checks. The [proof](PROOF.md) also shows that every generalized-line
high component rules out two or four low neighbors at any high
vertex. Including exceptional components, at least 40 of the 124
high vertices must have at least six low neighbors.

Run `bash replay.sh` with C++17, Python 3, zstd, and standard
shell tools. The witness verification uses exact arithmetic
and does not run numerical optimization. This does not close
the remaining spectrum or order 200.
