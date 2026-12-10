# Reproducibility and scope

- `scripts/verify_lean.py` builds the exact closure of `AuditEighth` in an empty temporary directory with Lean 4.36.0 and warnings as errors. It scans source tokens and the audit recursively checks the axiom dependencies of each declaration in the imported project. Only `propext`, `Classical.choice` and `Quot.sound` may occur. No Mathlib.
- `verify_eighth_regular_multistage_reblend.py` checks 30 rational moving-frame fixtures for preservation of old probes, cancellation of new probes, positive weights, normalization, and the displayed rate identity; its text certificate includes a digest of the exact fixture output data.
- `verify_eighth_high_codimension_census.py` enumerates every pairwise-nonacute subset of size six, seven or eight of the 80 nonzero vectors in {-1,0,1}^4 (9,992 total); the certificate records counts by profile. It is not an enumeration of real configurations.
- `verify_general_stereographic_upper.py` checks rational unit norms, signed-axis versus other dot-product bounds, scale inequalities, and the ordered surviving-pair count for its finite parameter grid, including gap eight. Its certificate records the number of checks.

`scripts/verify_fixtures.sh` compares exact replay output byte-for-byte to the three text certificates. `SHA256SUMS` covers the proof sources, scripts, documentation and recorded fixture outputs, but not itself. Python only uses the standard library. The finite checks do not establish the general theorem.
