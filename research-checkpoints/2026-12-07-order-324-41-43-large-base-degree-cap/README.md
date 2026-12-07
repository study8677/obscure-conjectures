# Order 324, degrees 41/43: a degree cap for all large ordinary bipartite bases

Each site in a large ordinary bipartite high-component base has degree at most 36. Degree 36 requires neighbor-degree sum at least 172, so a site with at most four sites on its own side has degree at most 35. This is a necessary constraint, not an exclusion of the row.

See [PROOF.md](PROOF.md). Run `bash replay.sh` with Python 3 and Lean 4.36.0 on PATH. The scripts check the closing numerical inequalities; Lean compiles with warnings treated as errors and prints its recursive axiom dependencies.
