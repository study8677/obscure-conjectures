# Verification

Prerequisites: Python 3, Bash for the finite replay, and Lean
`leanprover/lean4:v4.36.0` (commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`). No third-party Python
packages or Lean libraries are needed. Run from this directory:

```sh
python3 scripts/unpack_sources.py
bash scripts/replay_finite.sh
```

Set `LEAN_BIN` to the pinned executable if the default `lean` differs.
The first command checks the archive parts and complete source digests,
compares the two readable exemplars against the actual build inputs,
and cold-compiles all 141 project modules (including the audit driver)
with warnings treated as errors. The final audit traverses the actual
Lean environment (3,731 declarations), including private names, rejecting project axioms
and any recursive dependency outside `propext`, `Classical.choice`,
and `Quot.sound`. The final theorem prints its axiom dependencies
separately. See [cold-build log](certificates/LEAN_AUDIT.txt).

The independent Python command works in doubled coordinates with directed
integer interval arithmetic. It recomputes the positive intersection
gap and cap bounds, checks each of the 5,563 other chord labels for each
of the seed and its reflection, and checks separation from the unit
circumcircle. It regenerates the two-line [numeric certificate](certificates/INDEPENDENT_CAP106.jsonl)
and compares it byte-for-byte, then checks the expected pairs, counts,
and gap. It also independently enumerates 212 distinct pairs of
rotation-orbit support labels. The finite script does not prove the topology, even-order
minimality, exact total count, or any claim about other orders. The
212-face lower bound, including topology and distinctness, is the
Lean statement, not an extrapolation of the numeric replay.
