# A large ordinary bipartite base is forced in the 42/43 rank-five row

A graph realizing this row would have a unique ordinary bipartite line component on the high vertices whose base has at least 27 vertices. Its shifted-adjacency rank would be at least 26. This is a conditional restriction, not an exclusion.

Run `bash replay.sh` with Lean 4.36.0 and Python 3. Python independently checks the E8 lattice basis, its Gram form, and the exact projection budgets. Lean checks the numerical implications without Mathlib. The [proof](PROOF.md) explains why the lattice applies to exceptional components.
