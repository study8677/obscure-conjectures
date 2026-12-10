# Verified cases of the intermediate AWGN orthoplex conjecture

The Lean development verifies the Gaussian soft-energy limit
`4*k*(k-1)` for every integer `k >= 3` on the first five diagonals
`n-k in {1,2,3,4,5}`. It does not prove all of Conjecture 1.
The geometric squeeze is unconditional. The receiver-error formulation
uses the paper's published comparison as an explicit premise. **Review status: pending independent review.** This is an unreleased
main-branch result. It does not count as a resolution of the full conjecture.
See [review scope](REVIEW_SCOPE.md).

## Reproduce the fifth diagonal

    sha256sum -c SHA256SUMS
    LEAN_BIN=/path/to/lean-4.36.0 bash scripts/validate_lean.sh
    python3 -B scripts/verify_fifth_four_owned_rays.py
    python3 -B scripts/verify_fifth_owned_gram.py
    python3 -B scripts/verify_fifth_degenerate_owner_rows.py
    python3 -B scripts/verify_general_stereographic_upper.py

The finite replays respectively check static rational four-ray geometry
and its selected site count, rational owner-Gram corrections, a signed
clipping inequality on heavy-owned rows, and rational upper-construction
Gram arithmetic. They are not exhaustive checks over spherical codes or
substitutes for the Lean proof. See [the fifth-diagonal proof](PROOF_FIFTH_DIAGONAL.md)
and `FIFTH_COMPLETE_AXIOMS.txt`.

## Reproduce the seven-dimensional addition

    sha256sum -c SHA256SUMS
    LEAN_BIN=/path/to/lean-4.36.0 bash scripts/validate_lean.sh
    python3 scripts/verify_seven_dimensional_dispatch.py
    python3 scripts/verify_square_root_bridge.py
    python3 scripts/verify_degenerate_clipped_budget.py
    python3 scripts/verify_four_ray_closure.py

The Lean runner uses an isolated build directory and audits project
declarations recursively. The finite Python tests are independent
fixtures, not extrapolation to a limiting theorem. See the
[review checklist](REVIEW_SCOPE.md), [source mapping](SOURCE_SCOPE.md) and
`SEVEN_DIMENSIONAL_THEOREM_AXIOMS.txt`.

## Earlier verified cases and additional finite replays

In the extracted directory:

    sha256sum -c SHA256SUMS
    python scripts/verify_finite_lemmas.py
    python scripts/verify_projection_algebra.py
    python scripts/verify_reciprocals.py
    python scripts/verify_matrix_stability.py
    python scripts/verify_clipped_projection.py
    python scripts/verify_augmented_lift.py
    python scripts/verify_centroid_deviation.py
    python scripts/verify_indexed_branches.py
    python scripts/verify_ordered_rank_k_energy.py
    python scripts/verify_rank_one_selector.py
    python scripts/verify_transverse_projection.py
    python scripts/verify_block_energy_expansion.py
    python scripts/verify_stereographic_upper.py
    python scripts/verify_exp_series.py
    bash scripts/validate_lean.sh

Use Lean 4.36.0, no Mathlib. Set LEAN_BIN if Lean is not on PATH.
The Lean script compiles each module in a clean temporary directory.
The Python scripts independently test exact finite scalar selection,
probability caps, upper-construction Gram arithmetic, connected Gram
and inverse signs, rational reciprocal/nested brackets, and near-identity
solve inequalities, plus 320 exact rational fixtures for clipping,
inverse differences, and the scaled projection correction. The augmented
lift script checks 96 exact moving projection and affine-lift fixtures,
plus 100 exact grouped cross-tensor identities. The centroid verifier
checks 400 exact weighted-deficit, transverse-error, and retained-pair
fixtures; the indexed verifier replays 60 exact fixtures in each
of the affine and rank-one-normal branches, including exact indexed
limiting cross weights. The ordered-energy script checks 63 exact
fixtures for cross mass, tensor cancellation, and a synthetic tangent
majorant (not a numerical exponential). The rank-one selector script
checks 540 exact fixtures including tied maxima and single-sign cases.
The transverse-projection script checks 100 exact centroid fixtures for
the input dot bound, coordinate projection bound, and absorption. The
block-energy verifier independently checks 80 exact finite expansions,
including ordered uniqueness, weight mass, and score transfer. The
stereographic verifier checks 432 rational codes at endpoint and interior
scales; the exponential verifier checks 81 exact recurrence fixtures. These finite checks do
not verify the full asymptotic theorem.
