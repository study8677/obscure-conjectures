# A401089 candidate: clean compilation and recursive Lean audits

All 65 verbatim Lean source modules in this candidate compiled with Lean 4.36.0 and warnings-as-errors, without Mathlib. The compiled-module audit checked 4,454 declarations; a second source audit checked 4,458 local declarations. All checked axiom dependencies were from the standard allowlist. The four count differences occur in SelfNegativeScale and are covered by the source audit. Five exact finite Python replay drivers also reproduced the accompanying counts.

This is a verification checkpoint, not a formal release. The independent Codex CLI review has not been completed. Compiling and auditing the candidate does not substitute for checking that its definitions and statements match the original geometric problem.

- [Audit scope and replay instructions](PROOF.md)
- [Lean results](certificates/lean.txt), [per-module counts](certificates/module-counts.json), [exact finite Python counts](certificates/python-counts.json)
- [Source snapshot manifest](sources/manifest.json)

Run bash replay.sh with Lean 4.36.0 on PATH (or set LEAN_BIN to its absolute path). Use bash replay_python.sh to reproduce the finite Python ledger; Python 3 standard library only.
