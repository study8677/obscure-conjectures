# C5 half-pair matching: two more mixed profiles ruled out

[Proof](PROOF.md). The order-325 degree-36/37 mixed batch drops
from eight profiles to six. In four of the six survivors, no
C5 half pair is possible at all.

The standard-library checker, `python3 scripts/check.py`,
reconstructs the batch from prior witness keys, partitions it
by matching size, and verifies eleven exact rational branch
certificates. It does not recheck the prior witnesses.
`lean -DwarningAsError=true Certificate.lean` with Lean 4.36.0
checks the scalar bounds only. There is no full-row exclusion.
