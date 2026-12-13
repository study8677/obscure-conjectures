# D20 validation map

The three checks have different scope: source pins show what was checked,
the Lean kernel verifies the mathematical proof using imported declarations,
and the Python fixtures check finite examples or integer accounting. A
fixture pass is not a proof of the diagonal. A transcript hash check is not
a new Lean run.

## Independent replay

Run `sh scripts/verify_fixtures.sh` from the candidate package. It reruns
every row below, byte-compares generated certificates where indicated, and
exits nonzero on the first failure; `PASS` from a sub-check does not imply
the remainder of the script ran.

| Script | Checked scope | Stored artifact |
| --- | --- | --- |
| check_profiles_d20.py | Cross-check the 120 rank-ten integer profiles via ordered tuples and unordered tail partitions, then match recorded branch footprints. This check does not construct configurations or verify coverage by geometric proofs. | profile-census.json, byte compared |
| check_upper_d20.py | For gap 20, check the stereographic rational construction at k = 3, 4, 8, 15 and b = 8, 18, 288, 1024: 16 geometries, 10,232 direct unordered-dot checks, 48 scale/configuration fixtures and 30,696 pair-scale incidences. | upper-replay.txt, byte compared |
| check_four_cover_activations.py | Regenerate owner-labelled activation states and edges from the four-cover start (179 states, 1,777 transitions), and check the stored JSON directly. | four-cover-activations.json, compared by the script |
| check_three_history_frontier.py | Independently enumerate retained (covers, raw) = (0,3), (1,2) for three histories, ranks 1–3, and check the destination budget. | three-history-frontier.json, byte compared |
| check_two_spare_frontier.py | Enumerate retained (covers, raw) = (0,2), (1,1) for three histories, ranks 1–3, and check the extreme history-membership signatures. | two-spare-frontier.json, byte compared |
| check_three_tail_frontier.py | Enumerate the reachable abstract support states from (histories, covers, raw, dimension) = (0,3,6,7) and enforce the total-budget and decreasing-dimension invariants. | three-tail-frontier.json, byte compared |
| check_codim_five_support.py | For (histories, covers, raw) = (1,1,5), (1,2,4), (2,0,5), (2,1,4), count labelled subsets satisfying the necessary conditions at ranks 1–5. | codim-five-support.json, byte compared |
| check_three_history_raw_frontier.py | Enumerate three-history, three-raw subsets in dimension 4, with ranks 1–4 and the necessary raw/full-rank rules. | three-history-raw-frontier.json, byte compared |
| check_four_tail_seven_support.py | Check abstract support occupancy and integer count implications for the degree-seven four-tail routes. | four-tail-seven-support.json, byte compared |
| check_two_tail_support.py | Check the two-cover support ranks for 2–7 guards and count preservation under finite recursive absorption. | two-tail-support.json, byte compared |
| check_outer_dispatch_d20.py | Enumerate 121 integer outer profiles in two coordinate systems for sample k = 3, 4, 19, and check regular-deletion routing and the unique codimension-ten outer profile. | outer-dispatch.json, byte compared |
| check_all_history_raw_rank_d20.py | Independently check exact rational normalization on 23 constructed circuits where all three history labels are active, across 924 input orders; each fixture includes a tampered-weight negative control. | all-history-raw-rank.json, byte compared |
| check_four_tail_seven_cover_budget.py | For cover counts 2, 3, 4, enumerate ordered positive tail-rank decompositions of four and verify the two callback cover-budget inequalities. | four-tail-seven-cover-budget.json, byte compared |
| check_rank_ten_audit_ledger.py | Verify SHA-256, completion-line and root-declaration counts for six saved Lean transcript files and the digest of the 120-profile census; also check the separate completed integrated root transcript and its fresh compilation count. Does not rerun Lean. | rank-ten-audit-ledger.json, lean-branches/, overlay-integrations/ |
| check_outer_audit_ledger.py | Verify SHA-256, completion lines, and counts for the saved codimension-five, six, seven and eight overlay transcripts, and check the exact-source replay record of the codimension-five, codimension-eight, and codimension-nine roots. Does not rerun Lean. | outer-audit-ledger.json, outer-lean-branches/ and overlay-integrations/ |
| check_regular_frame_deletion.py | Exactly check 135 rational Gram examples: three regular frames, five scales, three signed cross-score assignments and three retained-pair scores. This tests positive definiteness, inverse positivity after clipping, Schur complement residuals and one-sided normalization, plus three missing-cap negative controls. It does not prove the general limit. | regular-frame-deletion.json, byte compared |
| check_rank_one_selection.py | Check exact scalar pair selection and uniqueness over 12,798 integer inputs (lengths 3–8, amplitudes −3 through 3, each multiset in two orders), 203,058 retained pairs, and 38,394 rational relative-error cases. Test two incorrect alternatives, omitting one block regardless of signs or keeping the pair of opposite-sign maxima. Does not check the continuous geometric projection estimate. | rank-one-selection.json, byte compared |
| check_plane_heavy_profiles.py | Enumerate 242,792 unordered sets of 2–5 distinct primitive integral rays in the coordinate box $[-3,3]^2$. Check the 760 accepted sets against their Gram component types and the signed 2×2 determinant dependence in the 448 connected triangles. Include explicit tests of an orthogonal singleton and of a five-ray set requiring two cap violations. This is a finite shape test, not verification of moving-centroid score witnesses. | plane-heavy-profiles.json, byte compared |
| check_bounded_planar_selection.py | Reproduce the planar half-plane/dependence selector for all 11,385 multisets of length 3–7 in $[-1,1]^2\cap\mathbb Z^2$. Check pair uniqueness, nonnegative total score and count, and compare with the sum of the largest target number of pair scores. The rejected fixed two-vertex removal has a negative remaining score. This is finite regression of the planar selector, not a check of any moving code sequence. | bounded-planar-selection.json, byte compared |
| check_planar_finite_cone.py | Check 256 admissible independent planar normal pairs in $[-3,3]^2$, 3,648 exact integer ray reconstructions and 32,240 tests that two feasible finite points have nonnegative dot. The finite points lie in $[-4,4]^2$; opposite normals and positive-dot normals are separate failed alternatives. Does not verify the compactness of the moving centroids. | planar-finite-cone.json, byte compared |
| check_owned_frame_relative_budget.py | Solve 48 rational Gram systems and check 768 relative-budget cases with exact fractions, including different growth rates of the heavy profiles. Check exact convex cancellation and coefficient balance in 12 spanning-triple fixtures. A matrix above the smallness threshold shows why the inverse-norm factor two cannot be assumed unconditionally. Tests abstract matrices and scaled vectors, not spherical realizability. | owned-frame-relative-budget.json, byte compared |
| check_clipped_and_joint_planar_macros.py | Replay 648 exact rational clipping budgets and solve 96 small Gram systems for 288 tests of the joint-macro and weighted single-member error bounds. An orthogonal-macros example shows their mutual score does not control a third receiver. These are abstract rational frames, not checks of spherical realizability. | clipped-and-joint-planar-macros.json, byte compared |
| check_bounded_selector_dimensions.py | Evaluate the sum of the largest target number of pair scores in 1,760 seeded integer-grid and 330 structured cases across dimensions 0–10. Ten explicit pairwise-negative simplices fail a stronger target that loses only $d-1$ labels. These are finite checks of the score cardinality, not proofs about moving codebooks. | bounded-selector-dimensions.json, byte compared |
| check_near_max_heavy_profiles.py | Compare the integer near-ceiling component formulas against 32,069 tagged partitions for dimensions 2–10 and three heavy counts per dimension. Check a rational positive-definite Gram pair with a negative cross dot to distinguish a regular pair from orthogonal singletons. The integer census is not a realizability test. | near-max-heavy-profiles.json, byte compared |
| check_many_singular_macro_budget.py | Check normalized macro and weighted-member inequalities and the two-resolvent identity in 1,908 exact rational cases each, from 72 abstract frame matrices with either three singular groups or three singular groups and one regular direction. The negative control shows two own-space-canceled macros may both point in the third space. This does not verify a moving sphere-code construction. | many-singular-macro-budget.json, byte compared |
| check_regular_polar_divergence.py | Invert 60 exact positive-definite Gram matrices of dimensions 1–5, verify 4,452 acute-polar score pairs, and reject pairwise nonpositive scores for each of 63,276 tested sets of more than the dimension. A positive normal dot gives a rational counterexample to the acute-polar conclusion. Finite algebra only; it does not test divergent sphere-code sequences. | regular-polar-divergence.json, byte compared |
| check_harmonic_singleton_retune.py | Verify 25 exact rational pair-plus-singleton retunings, including positive convex weights and 50 exact projected cancellations or orthogonality identities. Reversing the opposing-direction premise requires a negative singleton coefficient in a control. The fixtures are finite coordinate algebra, not spherical realizability or asymptotic claims. | harmonic-singleton-retune.json, byte compared |
| check_double_divergent_retune.py | Verify 100 rational polar products, 20 paired positive convex coordinate retunings into perpendicular planes, 45 four-source full-support retunings, 48 two-stage boundary retunings, and 48 auxiliary exact two-block inverse identities and row-support assertions. The inverse identities are optional algebra, not used to assert an asymptotic error estimate; the local owned-row score bounds in §2.22 are analytical. | double-divergent-retune.json, byte compared |
| check_single_simplex_activations.py | Check 378 exact rational polar-support separations and 48 exact affine simplex retunings with positive weights and the prescribed residual space. Finite algebra only, not an asymptotic proof or sphere-code verification. | single-simplex-activations.json, byte compared |
| check_two_unused_and_codim_four.py | Enumerate 792 sampled nonacute planar direction sets and classify them; verify 73,440 finite rational cross-row harmonic-budget identities, 576 mixed regular-plus-unused sample cap cases, and the rank-profile census in codimensions 0 through 6. Finite fixtures and exact integer census, not a continuum or sphere-code proof. | two-unused-and-codim-four.json, byte compared |
| check_outer_seven_saturation.py | Reproduce the codimension-seven integer routing in rank and height coordinates. Given the two family exclusions and 21 listed specific exclusions, the surviving 11 profiles have saturated height. Removing one specific exclusion yields an unsaturated negative control. Does not check any geometric exclusion. | outer-seven-saturation.json, byte compared |
| check_outer_eight_routes.py | Independently enumerate 27 low profiles at heights 7–9 and the high unsaturated profiles at heights 10–12, given the stated exclusions. The sole high profile is (11,4,3,4) in (h,a,b,q) order; one omission negative control in each range. Does not check geometric exclusions or the terminal witness. | outer-eight-routes.json, byte compared |
| check_outer_nine_frontier.py | Enumerate the final codimension-nine integer profile by two coordinate systems. Under 19 named exclusions, only four profiles with three tails, three covers and two to five raw labels remain; test one omission as a negative control. Does not check the geometric exclusions or the terminal witness. | outer-nine-frontier.json, byte compared |

The finite tests do not enumerate all real configurations, prove activation,
or prove the final real-number limit. The rational upper-bound script checks exact pair scores and bounds;
it does not evaluate the exponential or prove convergence.

## Lean verification

Use `python3 scripts/verify_lean.py --preflight-only` to validate the
toolchain, pinned bytes, and exact reachability of every listed project
module from the recursive audit root, without compiling that root. Use
`python3 scripts/selftest_lean_driver.py` to check the driver on a miniature
two-module project: verify the lightweight preflight and full small audit,
then reject a digest change, an unaudited extra module, a missing audit
census, and a forbidden proof token. These six regressions test only the
driver and do not compile the D20 proof.

The standalone checker `scripts/verify_lean.py` must start with empty
compiler outputs, check the unpacked pin manifest, compile the module DAG
using Lean 4.36.0 with `-DwarningAsError=true`, and reach
`AuditTwentiethPaper`. The audit visits all imported project declarations,
not just the displayed final theorem names. The only allowed axiom
dependencies are `propext`, `Classical.choice`, and `Quot.sound`. No
Mathlib is used. This is a large standalone source closure, not a
seconds-scale compile. Run with a disk-backed `TMPDIR` with sufficient
room for expanded sources and intermediate objects. Set `JOBS=1` if
memory is constrained, or increase it conservatively on a larger host. Disallowed source tokens and the kernel audit provide
separate checks. Completed overlay runs are diagnostic evidence, not a
replacement for verifying the entire exact source closure.

The independent Codex CLI review is a separate step; no verdict is
recorded as approved; see [review status](codex_review.md).

### Binding a complete audit to its source pins (publication gate)

After a successful `AuditTwentiethPaper` run, the
`scripts/validate_full_d20_audit_evidence.py` validator can derive a
certificate that binds the transcript to `LEAN_SOURCES.sha256`,
the pinned Lean 4.36.0 compiler version, the exact-source marker,
the fresh module records, and the all-project declaration count.
The saved transcript and certificate can be checked with the pinned manifest:

    python3 scripts/validate_full_d20_audit_evidence.py LEAN_SOURCES.sha256 certificates/full-exact-lean-audit.log --check-certificate certificates/full-exact-lean-audit.json
 This is an evidence-integrity
check, not a compiler execution or authentication of external
cache provenance. It rejects unfinished logs; it is not part of
the finite experiments above.

The finite `check_uniform_activation.py` script checks guard-support orthogonality for sampled nonacute Gram blocks and exact positive zero-sum coefficient-pivot merges for sampled affine systems. Its certificate does not verify asymptotic convergence or replace the proof.
