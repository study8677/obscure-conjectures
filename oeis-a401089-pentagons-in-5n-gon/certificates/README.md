# Reproduction certificates

The text files record the expected stdout from the five exact Python checks documented in the project README. From the project directory run `bash scripts/verify_fixtures.sh` to regenerate and compare each output. The tests are finite; the universal theorem is the Lean proof.

`SHA256SUMS` identifies the certificate payload. The Lean audit log is condensed to its final totals and toolchain in `lean-audit.txt`; regenerate independently with `bash scripts/audit_lean.sh`.
