# AWGN working checkpoint
For the existing three-diagonal physical-code geometric result, start with
PROOF.md, FORMALIZATION_SCOPE.md, and PACKING_AND_PUBLISHED_TRANSFER.md.
For the new auxiliary planar five-vector theorem and relaxed-transfer
counterexample, start with PLANAR_AUXILIARY_SCOPE.md and NOTES.md. This is not
a proof or counterexample for the entire original conjecture. No repository
submission or independent Codex approval is claimed.
The base geometric theorem was rebuilt from scratch: 98 modules, 2,816 local
source declarations. The 2 prior supplemental modules and 9 new modules were
recompiled, with 50 and 216 additional audited declarations respectively.
Run scripts/validate_lean.sh for one isolated rebuild of all included files.

## New at 04:40 UTC
PHYSICAL_FOURTH_DIAGONAL_0440.md describes:
1. the formally verified, unrestricted-gap geometric upper bound;
2. the exact antipodal structure of the new limiting branch at n−k=4;
3. the formally verified original-site lower bound in dimension 7 when
   the square-root-scaled midpoints are uniformly bounded in a fixed
   coordinate frame where the limiting axes are canonical;
4. what is still open, including unbounded midpoint scales and general k.
The conditional paper-facing upper corollary uses the published Eq. (34)
comparison; the probability theorem is not reproved in Lean.
The 04:30 full isolated rebuild passed all 109 modules (3,082 declarations).
The additional 11 modules were compiled and individually audited against
the allowed axiom whitelist; see LEAN_0440_SUPPLEMENT_VALIDATION.txt.

## Opposite directions at 05:30 UTC
`PROOF_N7_K3_MULTISCALE.md` describes the seven-dimensional analytic argument.
Lean now proves the complete two-heavy branch under the stated canonical-limit
data: `AWGNTwoRayDispatch.physical_two_rays_from_rescaled_limits` handles both
independent and opposite limiting directions. The opposite branch constructs
positive cancellation weights on a common tail, uses the moving normal graph
without square roots, and lifts a bounded or divergent scalar argument back to
three distinct physical site pairs. The theorem has no supplied finite-time
invertibility, cancellation, or score-transfer hypothesis.
`OPPOSITE_FOURTH_DIAGONAL_LEAN.txt` records the source check for this increment.
Run `python3 scripts/verify_opposite_fourth_diagonal.py` to replay the finite
rational checks and compare with `OPPOSITE_FOURTH_DIAGONAL_REPLAY.txt`.
The remaining three-direction degenerate and four-direction cases, plus the
global dispatch/glue, are not closed in Lean. This is not the full paper
conjecture and is not an approved release.

## Four-ray receiver estimates at 05:40 UTC
See FOUR_RAY_RECEIVER_SCOPE.md. The original-site mixed score transfer is
now verified for either orientation of a four-ray cross under the stated
exact moving-frame and small-coefficient hypotheses. The clean rebuilt
base has 169 modules and 4,338 audited declarations. The adjacent
incremental audit log records the verified additions. The four-ray theorem
still needs the unified hypothesis construction; the three-ray degenerate
case and global dispatch are separate remaining work.

## Completed four-heavy branch at 05:50 UTC
See FOUR_RAY_CLOSURE_SCOPE.md. For canonical-limit data and the four heavy
labels in the first four positions (any order within those positions),
Lean derives the lower bound 24, including opposite-pair cancellation,
orientation and exact energy-invariant reindexing. Degenerate three-heavy
and global glued dispatch are not covered by this theorem.

## All positive real scales, seven-dimensional case
Read PROOF_N7_K3.md for the standalone human argument and source mapping.
The uniform upper and lower bounds are now unconditional theorems about
the geometric exponential energy at every sufficiently large real scale,
not only named square-scale inputs. Square roots are constructed in the
Lean completion. AWGNSevenDimensionalPublicTheorem.lean gives both the
variational squeeze and the explicit published-transfer interface.
The adjacent proof/audit files and source notes describe the strict
((n,k)=(7,3)) scope. There is no independent Codex CLI approval, no main
branch change, and no claim that the original all-parameter conjecture is
resolved.
