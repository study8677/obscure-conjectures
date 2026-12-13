# Scope of the standalone finite checks

- `check_profiles.py`: 90 budgets satisfying the gap-17 integer identity,
  regular-site reduction range, and excess partition counts for residual
  ranks 5–8 when no site belongs to a regular block. The file also checks one
  rational example showing that deleting a vertex direction from an original
  triangle cannot be treated as a vanishing correction to every scaled score.
- `check_upper_d17.py`: 48 configured rational scales and 25,944 unordered
  score evaluations in four classes. It checks unit norm, distinctness,
  the four exact dot-product formulas and finite margins. It does not check
  the all-parameter lower bound or the ML probability transfer.
- `small_height_profiles.json`: 27 rank-eight low-height integer rows,
  given the recorded geometric cuts. Same residual-rank-eight arithmetic as
  the preceding diagonal; it does not prove a geometric exclusion.
- `sole_coarse_frontier.json`: tests that the high-frontier integer cuts
  leave only the tuple (11,4,3,4). This is not a realizability assertion.
- `plane_pair_roles.json`: 60 simple label-complement and cardinality
  records for selected pairs in the activated-plane bookkeeping. The check
  does not construct heads, prove orthogonality, or establish feasibility.
- `rank6_labels.json`: 21 rank-six integer triples and their coverage by
  named cuts. This tests the finite inventory independently of Lean but
  assumes the reductions underlying those cuts.

Run `bash scripts/verify_fixtures.sh` from the project. The Lean audit and
these finite checks are separate; neither is independent peer review.
