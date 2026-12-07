# Order 325: minimum-cost E8 with sixteen highs

[Proof](PROOF.md), C++ orbit replay, exact Python projection
checker, and Lean arithmetic certificate.

    bash replay.sh
    lean -DwarningAsError=true Certificate.lean

The C++17 stage independently regenerates the omission transcript
from the root fixture. Python checks the rank-deficient orbit,
affine projection enumeration and orientation degree filters,
ordinary coordinate recognition, and exact trace values. It can
also read the supplied transcript using `python3 scripts/check.py`.
Lean checks the numerical bounds with all local recursive axiom
reports. The root calculation is not fully formalized and no
independent Codex approval is claimed.
