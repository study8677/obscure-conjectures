# Verification record

- The exact transitive source closure built in Lean 4.36.0 with warnings as errors. The recursive kernel audit in AuditSixteenthPaper checked 73,864 declarations in 5,296 imported project modules; the audit driver is the 5,297th source module. The verification may reuse previously compiled entries whose transitive source fingerprints match.
- The standalone verifier materializes the hash-pinned pure Lean sources into a scratch directory, compiles with warnings as errors and runs the same recursive axiom whitelist audit. No Mathlib or separately installed project dependency is needed.
- Five independent finite checks passed. See [their precise scope](certificates/README.md). They do not replace the Lean proof of the full limiting theorem.
- Independent Codex CLI review could not be run to a verdict in this environment. No APPROVED verdict, GitHub Release, or Zenodo deposition is claimed.
