# Order 325: minimum-cost E8 with 19 highs

[Proof](PROOF.md), two exact Python stages, and Lean arithmetic
certificate. The first (exhaustive) stage may take many minutes;
the second is quick and defaults to the supplied complete transcript.

    python3 scripts/orbits.py 9 > /tmp/e8-19-orbits.txt
    cmp /tmp/e8-19-orbits.txt certificates/orbits.txt
    python3 scripts/check.py /tmp/e8-19-orbits.txt
    lean -DwarningAsError=true Certificate.lean

The first stage enumerates permissible omitted-pair masks and their
reflection orbits. The second checks the recorded representatives'
parity, rank and ordinary coordinates. Lean checks the orbit total
and rank count arithmetic and prints all local recursive axiom
dependencies; it does not formalize the orbit calculation. No
independent Codex approval is claimed.
