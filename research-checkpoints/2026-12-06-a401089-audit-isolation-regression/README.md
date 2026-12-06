# A401089 clean-build audit isolation

This checkpoint makes the build and audit roots explicit in the Lean audit driver used in the pentagon-count candidate. It verifies only the driver's three regression fixtures, not the all-order theorem or the full candidate audit. No independent Codex verdict is claimed.

Run bash replay.sh with Lean 4.36.0 on PATH (or set LEAN_BIN) and Python 3. See the [audit rationale](PROOF.md) and [exact replay](certificates/replay.txt).
