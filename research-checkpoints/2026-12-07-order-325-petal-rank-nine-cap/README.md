# Order 325: rank-nine cap for components with petals

[Proof](PROOF.md), exact Python replay and Lean arithmetic
certificate. This rules out all rank-ten through rank-twelve
components with petals in both rows, as well as larger ranks.
It does not exclude a full spectral row.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python recomputes the two code moment rows, combining coefficients
and the resulting contradiction. Lean checks the combination and
arithmetic contradiction, with recursive axiom reports on every
local declaration. The graph and code character-sum reasoning
are in the proof, not fully formalized here. No independent
Codex approval is claimed.
