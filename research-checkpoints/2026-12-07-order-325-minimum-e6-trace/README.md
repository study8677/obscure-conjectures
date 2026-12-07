# Order 325: minimum-cost E6 component trace

[Proof](PROOF.md), standalone Python replay and Lean arithmetic
certificate. At the minimum E6 cost the only possible component
order is twelve, and its fractional middle trace is bounded below.

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python verifies the size-by-size subset orbits, ranks, basis-bit
projections, sole deficit, and final trace values. Lean certifies
the final arithmetic and reports all local recursive axiom
dependencies. The enumeration and structural frame argument are
not formalized. No independent Codex approval is claimed.
