# Lau's unicyclic tripartite conjecture: explicit counterexamples

A triangle with **three leaves at each vertex** gives a 12-vertex graph with local antimagic **total** chromatic number exactly 4, not 3. This refutes [Lau's Conjecture 3.1](https://arxiv.org/html/2612.16288v1#S3). A triangle with exactly t leaves at each vertex needs 3 weights for t=0,1,2 and 4 for every t≥3. We do not claim minimality across all unicyclic tripartite graphs.

- [SHARP.md](SHARP.md): complete human proof of the sharp threshold for the equal-leaf family.
- [Bounds.lean](Bounds.lean), [ThreeLeaves.lean](ThreeLeaves.lean), [SmallGraph.lean](SmallGraph.lean): standalone proof of the **12-vertex** case, including the graph hypotheses, impossibility of three weights, and a proper bijective four-weight labeling. These files do not formalize the entire threshold.
- [scripts/replay_threshold.py](scripts/replay_threshold.py): independently checks the explicit complete weight and labeling fixtures for t=0,1,2,3. It does not enumerate or rule out three-weight labelings at t=3; that is the Lean and mathematical proof.
- [DISPROOF.md](DISPROOF.md): self-contained lower bound and explicit labeling for the infinite family.
- [SOURCES.md](SOURCES.md): primary statement, scope, and source checks.
- [Lower.lean](Lower.lean), [Witness.lean](Witness.lean), [Disproof.lean](Disproof.lean): standalone Lean 4.36.0 verification of the **57-vertex** witness and its optimality, not the whole infinite family. Graph incidence, connectivity, the 3-coloring and absence of a cycle involving a leaf are checked.
- [scripts/replay.py](scripts/replay.py): independently constructs the graph, tests its structure and the two label-sum bounds, checks the bijection and computes all weights. By default it checks t=18; a different t≥18 can be passed explicitly. It does not enumerate all possible total labelings.
- [certificates/](certificates/): exact replay, strict Lean audit, and checksums.
- [codex_review.md](codex_review.md): independent review status.

Run `bash scripts/check.sh` from this directory with the pinned Lean 4 toolchain and Python 3 available. No Mathlib is used.
