# Order 324, degrees 40/43: at least one large base has smaller side at least three

The rank, mode and normalized projection-cost packing excludes the hypothesis that every large ordinary bipartite base has smaller side at most two. This is a necessary structural condition, not a spectral-row exclusion.

See [PROOF.md](PROOF.md). Run the replay script with Python 3, C++17 and Lean 4.36.0 on PATH. The integer dynamic program checks all 291 large-component profiles, with every cost rounded down for a conservative exclusion. Lean checks the listed arithmetic lemmas with warnings treated as errors and prints recursive axiom dependencies.
