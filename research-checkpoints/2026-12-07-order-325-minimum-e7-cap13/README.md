# Order 325: minimum-cost E7 cap of thirteen highs

[Proof](PROOF.md), exact root-section replay and Lean arithmetic
certificate. This excludes the fourteen-high component at the
minimum E7 cost in both rows, not the entire candidate spectra.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

The Python script replays the omission and induced-degree
filters, coverage by independent bases, exact low-bit projections,
and applicability against every relevant omission mask, then
checks the scalar contradiction. It uses the local Gram fixture
from the prior cap proof. Lean certifies the final arithmetic and
reports recursive axioms. The entire root calculation is not
formalized and no independent Codex approval is claimed.
