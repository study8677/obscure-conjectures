# Verification

Run `python3 scripts/verify_lean.py` with Lean 4.36.0, commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The driver checks the
exact source manifest, rebuilds its import closure in an empty
directory with warnings as errors, and recursively audits all project
declarations, allowing only `propext`, `Classical.choice` and
`Quot.sound`. It needs no Mathlib. Pass `--preflight-only` to check
only the source manifest and import closure.

The formal original-range endpoint is
[`AwgnCompletion.conjecture_one_exact_range`](lean/AWGNConjectureOneExactRange.lean).
The all-scale geometric statement and its proof do not take the
paper's communication-theoretic estimate as a hypothesis.
Only the transfer to exact ML error uses the explicit Eq. (34) premise.

`sh scripts/replay_finite.sh` runs 26 finite Python checks. The 25
previous fixtures test exact examples of the stage invariants and a
gap-21 upper construction; they do not determine any real limit. The
added `check_upper_intermediate.py` evaluates the unit-vector formulas,
distinct labels, inner products and multiplicities, and exact scale
inequalities on the 9 gaps, 4 values of \(k\) and 3 bases listed in
the script. It checks 108 geometries and 324 exact scale fixtures;
no other values are checked by that script.

## Exact replay inventory

- [`check_absorption_ledger.py`](scripts/check_absorption_ledger.py): Exact finite test of every nonempty guard subset, for up to 9 labels.
- [`check_absorption_pivots.py`](scripts/check_absorption_pivots.py): Exact checks of global inherited/centered rows and half-mass bounds.
- [`check_activation_ledger.py`](scripts/check_activation_ledger.py): Independently replay finite D21 activation count states, not geometry.
- [`check_actual_projection.py`](scripts/check_actual_projection.py): Exact rational block-axis, owned Gram and nested residual fixtures.
- [`check_cross_row_budget.py`](scripts/check_cross_row_budget.py): Finite exact stress cases for the scalar cross-child row budget.
- [`check_extremal_geometries.py`](scripts/check_extremal_geometries.py): Construct and exactly verify the two maximum-codimension Gram profiles.
- [`check_frame_limits.py`](scripts/check_frame_limits.py): Finite rational tail samples and a missing-floor negative control.
- [`check_guard_support.py`](scripts/check_guard_support.py): Finite rational replay of support/sign conditions, not geometric proof.
- [`check_guarded_simplex.py`](scripts/check_guarded_simplex.py): Exact finite examples of guard support, exterior orthogonality and joint rank.
- [`check_harmonic_pivots.py`](scripts/check_harmonic_pivots.py): Replay finite exact harmonic mass and centered coefficient identities.
- [`check_inherited_capacity.py`](scripts/check_inherited_capacity.py): Finite rational checks for the inherited-scale and row-budget identities.
- [`check_moving_normal.py`](scripts/check_moving_normal.py): Rational finite checks for square brackets, exact charts and scale transfer.
- [`check_moving_retune.py`](scripts/check_moving_retune.py): Exact finite fixtures for general-basis retuning and harmonic mixing.
- [`check_numeric_history.py`](scripts/check_numeric_history.py): Exact regression replay of frozen supports, scores and history transport.
- [`check_original_affine.py`](scripts/check_original_affine.py): Exact finite fixtures for original weights, initial centering and guard splitting.
- [`check_outer_dispatch.py`](scripts/check_outer_dispatch.py): Exact site-count profiles only; does not prove geometric realizability.
- [`check_physical_merge.py`](scripts/check_physical_merge.py): Rational end-to-end fixtures: physical weights, inherited/new pivots and budgets.
- [`check_projection_tail.py`](scripts/check_projection_tail.py): Exact finite relative-score replay with known coordinate-owned axes.
- [`check_reachable_history.py`](scripts/check_reachable_history.py): Finite replay of exact old-to-new support and guard transport.
- [`check_relative_scores.py`](scripts/check_relative_scores.py): Exact relative-error tests, including a wrong-denominator control.
- [`check_stage_state.py`](scripts/check_stage_state.py): Rational checks for complement construction, partitions, and cross-deficits.
- [`check_stage_transitions.py`](scripts/check_stage_transitions.py): Exact finite checks of concrete promotion and absorption bookkeeping.
- [`check_terminal_pair_lift.py`](scripts/check_terminal_pair_lift.py): Reproduce timewise lifts to distinct original-block pairs exactly.
- [`check_upper_d21_legacy.py`](scripts/check_upper_d21_legacy.py): Independent finite rational checks for the upper-bound construction, gap 21.
- [`check_upper_intermediate.py`](scripts/check_upper_intermediate.py): Independent finite rational checks for the upper-bound construction, sampled gaps 1 through 37.
- [`check_weighted_frame_bridge.py`](scripts/check_weighted_frame_bridge.py): Exact synthetic checks of affine deficit, local-score and frame bridges.

Every generated fixture is compared byte for byte to its checked-in reference.
The legacy dispatch script performs assertions and emits a summary instead.
Neither the legacy nor the expanded fixtures is the all-parameter proof.

The optional [source-pack self-test](scripts/selftest_source_pack.py) checks
that the materializer rejects a damaged part, a wrong aggregate digest
and a wrong individual source digest. See [the output](certificates/source-pack-selftest.txt).
It does not compile Lean or check the theorem.

## Recorded source build and audit

The [recorded build](certificates/lean-audit.txt) starts in an empty Lean object directory and reports the audit of 9,157 declarations in 416 declaring modules, plus its audit root. Continuation segments, if recorded, use only the same build’s hash-checked objects for this exact source manifest and toolchain. The standard reproduction command always uses an empty output directory. Verify recorded certificate bytes from this directory with `sha256sum -c certificates/SHA256SUMS`.

The current proof archive uses 417 rather than 496 modules.
Two files change imports only: the convex-hull minimum uses its direct
scalar-trichotomy dependency, and sparse support imports its indexed
centroid-profile helper directly. The Lean statement and proof bodies,
the 11 visible exemplars, and the finite replays are unchanged. The
previous recorded build is preserved at
[the proof commit](https://github.com/study8677/obscure-conjectures/blob/9dbf51779078c70137f0ac60740ca216d994a1c0/awgn-orthoplex-intermediate-conjecture/certificates/lean-audit.txt).
Independent review is still pending.
