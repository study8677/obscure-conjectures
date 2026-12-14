# Reproducing the evidence

From this directory with Python 3 and Lean 4.36.0:

```sh
python3 scripts/unpack_sources.py
python3 scripts/check_discriminants.py
```

Set `LEAN_BIN` to an explicit Lean executable if needed. The first command verifies the archive fingerprint and every Lean source hash, checks the pinned compiler commit, and compiles all modules in an empty object directory with no Mathlib and warnings as errors. Its recursive audit of imported project declarations permits only `propext`, `Classical.choice`, and `Quot.sound`. See the [clean build log](certificates/LEAN_AUDIT.txt).

The second command checks 90,860 chord-pair representatives at every odd order from 3 through 41 by reducing the discriminant in ℤ[X]/Φₙ(X). It fixes the first chord with one endpoint 0 and each possible shorter span; rotations cover all possible first chords. It then considers every unordered pair of endpoints for the second chord, skipping the identical label, and rejects any zero discriminant. The certificate also records diagnostics at even orders 4, 6, 8 and 12, skipping coincident circumcircles from two polygon diameters and requiring at least one actual zero discriminant across those fixtures. This is neither a count of intersection points nor a check for triple concurrence. See the [finite exact certificate](certificates/INDEPENDENT_EXACT_REGRESSIONS.json).
