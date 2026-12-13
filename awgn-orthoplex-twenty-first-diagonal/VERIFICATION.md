# Verification

Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
No Mathlib, generated object code, or dependency downloads are needed.
The exact sources are listed in `LEAN_MODULES.txt` and hashed in
`LEAN_SOURCES.sha256`. Imports from the previously published toolkit
are copied from the pinned D20 checksum manifest; all necessary sources
are included here without requiring another checkout.

`python3 scripts/verify_lean.py` checks source pins, forbidden proof
shortcuts, and import reachability. It builds every project module with
warnings as errors in a new temporary directory and then checks all
imported project declarations in `D21PaperClosureAudit.lean`. No
declaration may be a project axiom or depend transitively on an axiom
other than `propext`, `Classical.choice`, and `Quot.sound`.
An optional `--preflight-only` skips compilation and axiom checking.

Formal endpoints:

- `AwgnD21.GeneralSequentialLower.sequential_tangent_lower`: sequential
  geometric lower bound under the common scaled pair cap, with no
  premise enumerating limiting shapes.
- `AwgnCompletion.twenty_first_diagonal_soft_optimum_limit`: the
  optimized soft limit for all \(k\ge3\) on \(n-k=21\).
- `AwgnCompletion.twenty_first_diagonal_error_limit_of_published_bound`:
  error limit using the explicitly stated Eq. (34) hypothesis.

## Independent finite replay

`sh scripts/replay_finite.sh` runs exactly the scripts below.
Their Python arithmetic checks finite inputs, not Lean declarations,
geometric existence for arbitrary dimensions, or the SNR limit.
Each JSON/text comparison is byte for byte. The dispatch script runs
its own assertions and reports a summary instead of comparing JSON.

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
- [`check_upper_d21.py`](scripts/check_upper_d21.py): Independent finite rational checks for the upper-bound construction, gap 21.
- [`check_weighted_frame_bridge.py`](scripts/check_weighted_frame_bridge.py): Exact synthetic checks of affine deficit, local-score and frame bridges.

The optional [source-pack self-test](scripts/selftest_source_pack.py)
uses temporary copies and checks that the materializer rejects a
damaged archive part, a wrong aggregate archive hash, and a wrong
individual Lean-source hash. It does not compile Lean. Its output
is recorded in [the self-test certificate](certificates/source-pack-selftest.txt).

## Recorded cold verification

The [cold-build log](certificates/lean-audit.txt) records 496 strict modules and a recursive audit of 10,358 declarations in 495 declaring modules. Check the recorded certificate bytes from this directory with `sha256sum -c certificates/SHA256SUMS`.
