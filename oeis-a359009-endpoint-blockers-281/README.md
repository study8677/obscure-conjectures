# An endpoint-only blocking rule fails at order 281

In the [A359009](https://oeis.org/A359009) diameter-circle arrangement, the circles with endpoint labels `(0,9)` and `(24,142)` intersect twice. The circle `(2,220)` has opposite signed powers at their crossings, but no circle sharing one of their four defining endpoints does. This refutes the auxiliary witness restriction, not the original odd-order digon assertion. It neither exhibits a digon nor asserts a first order at which this restriction fails. The earlier refutation of the odd-order digon assertion is separate: [Shubham Phal's submission](https://github.com/lefttosolve2/open-math-agents/pull/225166).

- [Mathematical proof and precise scope](PROOF.md).
- Run `python3 scripts/verify_certificate.py` to check the supplied integer root enclosure, source literal agreement, strict crossing, strict outsider sign, and all 1,112 non-support incident pairs. No floating-point arithmetic and no search for a replacement witness.
- Run `python3 scripts/verify_lean.py` with Lean 4.36.0, setting `LEAN_BIN` if needed. The rebuild uses an empty object directory, requires warning-free compilation and runs a recursive audit of all project declarations. Use `LEAN_JOBS=2` or leave the default.
- Independent Codex CLI adversarial review: **pending**. No Release or Zenodo update.

Only this auxiliary claim is proved here; there is no novelty or priority claim about other existing results.
