# Exactly 2,310 digons at order 1,155 (OEIS A359009)

This directory determines the exact count at one order of the regular-polygon diameter-circle arrangement. Every digon here is bounded. This does not determine the second-smallest odd order with a digon.

- The proof is in [PROOF.md](PROOF.md).
- The final standalone Lean theorem is [exactly_2310_physical_digons_1155](lean/PhysicalAllRows1155.lean). It enumerates every physical digon by a list of length 2,310 with no duplicates, without assuming the region is bounded. Its [chart-coordinate lemma](lean/ExactCountAllRows1155.lean) counts bounded digons, and the verified affine correspondence and [exterior-face argument](lean/NoUnbounded1155.lean) transfer that count to the full arrangement.
- Run `python3 scripts/verify_lean.py` with Lean 4.36.0 available on the path, or set `LEAN_BIN` to its pinned binary. This rebuilds from an empty object directory, rejects forbidden proof constructs, compiles with warnings as errors, and recursively audits the project declarations.
- Run `python3 scripts/verify_exact_count_certificate.py` to verify the directed rational interval cuts over all 96,383,234 normalized slots, all 170 residual keys (163 grid blockers, six third-circle blockers and one seed), the auxiliary integer-polynomial boundary check for 166,753 length pairs, and the surviving seed construction and clearance. The cut coordinates are the explicit integer literals in the 577 Lean row sources, and the residual witnesses are stored as readable JSON. The replay parses the row literals without executing Lean, reassembles the canonical numeric certificate in a temporary directory, and verifies its SHA-256 before checking it. The replay does not use a floating search. Geometry/topology are checked by Lean rather than by the Python arithmetic.

Independent Codex CLI adversarial review: **pending**. This is not a Release or a Zenodo update.
