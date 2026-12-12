# Verification record

- The closing modules compiled under pinned Lean 4.36.0 with warnings as errors. The recursive kernel audit from `AuditFifteenthPaper` passed 50,465 declarations in 3,444 imported project modules; the audit driver is the 3,445th listed source module.
- The retained check used an existing compiled dependency cache. The supplied standalone verifier checks every source hash, compiles into an empty directory, and runs the same recursive whitelist audit. A fresh full build is not instantaneous.
- The independent finite fixture suite passed. See [fixture scope](certificates/README.md) for its precise limits. The full all-parameter result comes from the Lean proof, not these finite fixtures.
- No independent Codex CLI verdict has been issued. This work is not in a GitHub Release or Zenodo archive.
