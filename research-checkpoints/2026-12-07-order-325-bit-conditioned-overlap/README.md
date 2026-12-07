# Order 325: bit-conditioned overlap reductions

Partial progress on the resistance-regular graph question from
[Khan–Haidar, arXiv:2611.21670](https://arxiv.org/abs/2611.21670).
See [proof and scope](PROOF.md). A probe proves a type must be absent
or present, not that the entire profile is impossible.

    python3 scripts/check.py
    python3 scripts/check_bit_ranges.py
    lean -DwarningAsError=true Certificate.lean

Use a checkout of the progress branch. Python uses only the standard
library and imports the unchanged model, lattice and propagation code
from the preceding checkpoints. The first command checks all saved
probes and any closing tree. The second independently checks both
overlap endpoints for each possible low Gram bit. Lean 4.36.0 proves
the elementary weighted-bit bound and omission of the vertex itself,
not the graph model or the certificate collection.
