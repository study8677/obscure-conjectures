# Order 325: no all-cocktail-party packing in 36/37

[Proof](PROOF.md), exact Python replay, and Lean arithmetic
certificate. The result excludes the entire singleton-petal-only
class of high-component packings, not mixed packings or the full
candidate spectrum.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python checks the size and projection inequalities, residual
intervals, exact Hamming-distance possibilities, and scalar
counting contradiction. Lean checks the numerical counting
pieces and reports all recursive local axiom dependencies.
The graph and residual geometry are not fully formalized and
no independent Codex approval is claimed.
