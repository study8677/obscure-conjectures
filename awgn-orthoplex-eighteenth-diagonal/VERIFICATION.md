# Reproduce the checks

From this directory, with Python 3.10 or later and Lean toolchain
`leanprover/lean4:v4.36.0` available:

```sh
sh scripts/verify_fixtures.sh
python3 scripts/verify_lean.py
```

The first command checks the pinned finite-profile census, rational
upper-bound configurations and support/count identities:

- All 100 gap-18 integer rank budgets and 84 unsaturated multicovers in the stated census, plus near-saturated rank and height bookkeeping for residual dimensions 3 through 30.
- 16 rational upper-construction geometries with 9,160 exact unordered dot-product checks. Unit norms, distinctness, and type counts are checked directly; three scales per geometry give 48 tests of the four scaled type bounds, covering 27,480 pair-scale incidences.
- Aligned three-cover first steps (208 cases) and recurrence (319 support masks).
- Three-cover residual descent (1,704 abstract next supports) and two-tail label bookkeeping (2,602 continuation routes).

These checks do not replace the lower-bound
proof or claim that every abstract support is geometrically realizable.

The second command materializes the SHA-256-pinned source archive into
a temporary directory and compiles the exact import closure from scratch,
treating warnings as errors. It checks the source tokens and recursively
audits all project declarations at `AuditEighteenthPaper`. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed.
There is no Mathlib dependency. The visible files in `lean/` are
reading copies; the pinned archive contains the entire source closure.
