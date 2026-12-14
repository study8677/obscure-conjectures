# Reproducing the evidence

From this directory, with Python 3 and the version in
[`lean-toolchain`](lean-toolchain):

```sh
python3 scripts/unpack_sources.py
python3 scripts/check_integer_indices_and_square.py
```

Set `LEAN_BIN` to a Lean 4.36.0 binary if it is not on PATH.
The unpacker checks the archive and each fragment's SHA-256,
then compares the checked-in Lean entry points to the recovered
copies. The verifier checks all source hashes, enforces the pinned
Lean commit, and builds the whole import closure in an empty
temporary object directory with `-DwarningAsError=true`, without
Mathlib. The audit inspects public and private project declarations
in the imported modules and recursively allows only `propext`,
`Classical.choice`, and `Quot.sound`. The
[clean build log](certificates/LEAN_AUDIT.txt) records the result.

The independent Python script uses integers and exact fractions.
It checks 175,480 chord pairs at each of two angular indexing
stages for m=1 through 40, including 173,840 noncentral cases
for the adjacent-lens angle and parity test. The center-lens
grid check covers 2,002,000 vertex indices for m=1 through 1,000.
For the square it reconstructs the five carriers from the six
vertex pairs, checks the two tips and the anchor and origin,
and checks powers and vertex exclusion at 979 rational side-arc
points and 489 rational circumcircle-arc points using positive
parameter numerators and denominators up to 40. The
[JSON certificate](certificates/INDEPENDENT_EXACT_REGRESSIONS.json)
records these finite checks. It is not a face census, a proof
of the continuum clearances, or a check at arbitrary orders;
the symbolic and Lean proofs handle the all-order result.
