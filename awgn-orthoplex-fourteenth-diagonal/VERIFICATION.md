# Verification record

- Lean 4.36.0. The closing modules compiled with warnings as errors. The recursive kernel audit from `AuditFourteenthPaper` passed 49,164 declarations in 3,318 imported project modules; the audit driver itself is the 3,319th source module.
- The retained local check used the existing compiled dependency cache. The included verifier checks every source hash, compiles in an empty output directory, and performs the same recursive whitelist audit. A fresh full build is not instantaneous.
- The independent finite fixture suite passed. See [fixture scope](certificates/README.md) for what it does and does not check.
- The read-only independent Codex CLI review has no verdict. This is an unreleased result.
