# Reproducibility

Run `bash scripts/verify_fixtures.sh` from this project. The SHA-256 manifest covers the five deterministic stdout certificates. Each verifier uses exact integer or rational arithmetic without external Python packages.

- `twelfth_upper.txt`: unit norms, ordered-pair count, and exact score bounds for unordered pairs at the listed finite scale samples for the gap-12 upper construction.
- `guard_family_calibration.txt`: finite two-macro guard-family balance and calibration.
- `double_history_calibration.txt`: finite opposition, positivity, normalization and calibration fixtures for two historical blocks.
- `full_guard_circuit_reduction.txt`: finite support-containment and proper-dependency checks in full-rank guard frames.
- `residual_census.txt`: exhaustive arithmetic coverage of the 21 candidate label triples and the 15 triples surviving the shape constraints at heights 7–9; does not test the geometric case exclusions.

These samples do not test the full prelimit AWGN hypotheses or replace the Lean proof. Run `python3 scripts/verify_lean.py` with the pinned Lean toolchain to build from scratch and recursively audit project declarations.
