# Order 324, degrees 40/43: at least one large base has smaller side six or seven

Every large ordinary bipartite base has smaller side at most seven, and at least one must have smaller side at least six. The final six profiles with all large smaller sides at most five fail a half-integral projection bound. This does not exclude the spectral row.

See [PROOF.md](PROOF.md). Run the replay script with Python 3, C++17 and Lean 4.36.0 on PATH. C++ checks the integer packing, Python independently checks the required outside-component type and rational closing inequalities, and Lean checks the closing arithmetic with warnings treated as errors and prints its recursive axiom dependencies.
