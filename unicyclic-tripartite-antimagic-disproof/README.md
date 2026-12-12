# Lau's unicyclic tripartite conjecture: an explicit counterexample

A triangle with 18 leaves at each of its three vertices has local antimagic **total** chromatic number exactly 4, not 3. This refutes Conjecture 3.1 of [arXiv:2612.16288v1](https://arxiv.org/html/2612.16288v1). The human proof gives a counterexample for every number of leaves per vertex at least 18. It does not assert that 57 vertices is minimal.

- [DISPROOF.md](DISPROOF.md): self-contained lower bound and explicit labeling for the infinite family.
- [SOURCES.md](SOURCES.md): primary statement, scope, and source checks.
- [Lower.lean](Lower.lean), [Witness.lean](Witness.lean), [Disproof.lean](Disproof.lean): standalone Lean 4.36.0 verification of the **57-vertex** witness and its optimality, not the whole infinite family. Graph incidence, connectivity, the 3-coloring and absence of a cycle involving a leaf are checked.
- [scripts/replay.py](scripts/replay.py): independently constructs the graph, tests its structure and the two label-sum bounds, checks the bijection and computes all weights. By default it checks t=18; a different t≥18 can be passed explicitly. It does not enumerate all possible total labelings.
- [certificates/](certificates/): exact replay, strict Lean audit, and checksums.
- [codex_review.md](codex_review.md): independent review status.

Run `bash scripts/check.sh` from this directory with the pinned Lean 4 toolchain and Python 3 available. No Mathlib is used.
