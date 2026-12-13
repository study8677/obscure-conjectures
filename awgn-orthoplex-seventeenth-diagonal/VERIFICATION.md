# Verification

- Lean 4.36.0, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, with warnings treated as errors.
- The strict exact-source build and recursive axiom audit passed for **75860 declarations in 5495 imported project modules**. The audit driver is the 5496th source module.
- No Mathlib dependency, proof holes, project axioms, `native_decide`, or `Lean.ofReduceBool`. The allowlist is `propext`, `Classical.choice`, and `Quot.sound`.
- The verification reused only compiler objects whose SHA-256 source and transitive dependency fingerprints were matched. The audit module was freshly compiled. The standalone source verifier can instead reproduce it from an empty directory, without the private compiler cache.
- The independent finite fixtures were replayed: 90 integer budgets; 48 rational scale/configuration checks with 25,944 unordered scores; 27 low-height rows; one residual coarse tuple; 60 plane-role rows; and 21 rank-six triples. Their limits are documented in [certificates](certificates/README.md).
- An independent Codex CLI verdict is still pending. See [REVIEW_STATUS.md](REVIEW_STATUS.md).
