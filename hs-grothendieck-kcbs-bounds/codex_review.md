# Codex CLI Adversarial Peer Review — arXiv:2611.24604v1 Conjecture 2 (Rank-One KCBS Bounds)

## Round 1 (Full Lean 4, Axiom, Proof & Numerical Audit)

**Peer Review**

The core rank-one bound is sound. I found no dimension restriction, missing orthogonality hypothesis, or unhandled degenerate case that weakens the result. Both requested commands passed. The repository nevertheless needs revision: it overstates what Lean proves about sharpness, states an incorrect optimization identity in the higher-rank discussion, and claims numerical coverage the shipped script does not provide.

**Lean and Scope**
- `lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Verify.lean` exited **0**, with **zero errors and zero warnings**. A separate recursive axiom audit of **all 690 file-local declarations**, including generated declarations, found only `propext`, `Classical.choice`, and `Quot.sound`. No declaration depends on `sorryAx` or `Lean.ofReduceBool`; there is no executable use of `native_decide`.
- `rank_one_commutator_norm_sq_le` and `rank_one_commutator_attained` give the upper bound on every test vector and a unit vector attaining it, including at both endpoint overlaps (`lean/Verify.lean:480`, `lean/Verify.lean:553`). `kcbs_pentagon_single_index_bound` covers every unit state and every minimizing index, including ties. `wu_conjecture_2_rank_one` then removes the choice of index and gives the required maximum bound (`lean/Verify.lean:1936`, `lean/Verify.lean:2010`).
- This resolves the rank-one case of Wu’s v1 Conjecture 2 and extends the single-index estimate in Eq. (27) of Theorem 10, not every qutrit identity. The Lean file uses custom scalar and inner-product interfaces rather than a standard operator API. The bridge is mathematical, not machine-checked here: choose a unit generator of each rank-one orthogonal projector; adjacent zero products become orthogonality of the generators. The projector sum acts on their at-most-five-dimensional span and vanishes on its orthogonal complement, so the spectral formulation imposes no ambient dimension or completeness assumption. State in both documents that arbitrary higher-rank projectors and Eq. (20) remain open and are not resolved here. citeturn1view0turn1view1turn0view1
- **Sharpness is overstated.** `kcbs_optimum_equality` proves a scalar identity, not the existence of an attaining pentagon and state or the universal KCBS maximum (`lean/Verify.lean:2064`, `README.md:12`, `README.md:21`, `PROOF.md:29`). The standard real pentagon with azimuths \(4\pi j/5\), common height \(5^{-1/4}\), and state \(e_3\) supplies a witness by direct calculation. Either formalize that witness or distinguish hand-checked attainment from the machine-checked scalar identity. Also correct “holds only in dimension 3” (`PROOF.md:10`): a qutrit configuration retains the identity when embedded in higher dimension.

**Five-Step Proof**
- **1–2. Commutator and reduction:** The norm computation and attainment are valid. The complementary-residual Cauchy–Schwarz argument gives the generalized pentagramma minor; the real weighted cycle is an upper comparison, not a claim that an arbitrary complex cycle can be rephased to a real one. State the \(S=0\) case before dividing \(S^2\le(2+T)S\) by \(S\).
- **3. Degenerate cases:** The \(T=0\) split is valid. A zero edge leaves a forest whose nonzero edges can be rephased componentwise. A unit edge forces its neighboring edges to vanish, and the remaining contribution has the required nonnegative sign.
- **4–5. SOS and vertices:** The four leading pivots are strictly positive for the parameter range used, so the determinant sign controls the last SOS coefficient. The AM–GM linearization and quadrilateral vertex checks cover the endpoints, including \(x_1=0\). In the final vertex argument, spell out that \(s+q\le1\) uses both complementary pairs (`PROOF.md:139`). Define \(H_0\) explicitly as the weighted adjacency matrix, not the Gram matrix (`PROOF.md:88`, `README.md:16`).
- **Higher-rank appendix:** The compression needs a convention when \(P_i\psi=0\), for example \(Q_i=0\) (`PROOF.md:156`). More seriously, the claimed **minimum** over the open simplex need not exist (`PROOF.md:160`). For a matrix with only \(M_{11}=1\) nonzero, the inner objective is \(1/\alpha_1>1\) throughout the open simplex and approaches \(1\) at its boundary. Replace `min` with `inf`, or give a closed-simplex formulation that handles zero rows.

**Numerical Reproduction**
- `python3 scripts/verify_numerical.py` exited **0**. It reported a maximum SOS residual of `2.13e-14` over 500 samples, `max(V−T) = −0.02360534` over 50,000 rank-one samples, and sampled LP maxima of `0.99678676` and `0.99940710` for the `4×4` and `5×5` cases. All 80 LP solves succeeded in an instrumented rerun.
- The driver does **not** run the advertised standalone vertex checks or higher-rank experiments, and the shipped files do not reproduce the multistart, facet-scan, or SDP claims (`scripts/verify_numerical.py:7`, `scripts/verify_numerical.py:96`, `PROOF.md:155`, `PROOF.md:161`). The LP enumerates sign constraints for fixed sampled directions and solves in floating point; it is not a global certificate. The script also silently skips unsuccessful LP solves and can report a passing maximum even if none succeed (`scripts/verify_numerical.py:91`). Make failures visible and narrow the documentation to the checks actually shipped, or provide the missing experiments.
- **Missing review link:** `README.md:44` links `PROOF.md` but not `codex_review.md`, which is absent from the repository.

VERDICT: NEEDS_REVISION

---

## Round 2 (Final Sign-Off)

**Round 2 Sign-Off**
- **Lean:** `lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Verify.lean` exited 0 with zero errors and warnings. A recursive audit of all 790 file-local declarations found only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or `Lean.ofReduceBool` dependencies and no `native_decide` invocations.
- **Sharpness:** `PentagonKCBS.wu_conjecture_2_rank_one_sharp` constructs five explicit unit vectors in `Vec3 K`, proves adjacent orthogonality, and supplies a unit state attaining \(V=\sqrt5-2=\max_k(T_kT_{k+1})\). This is distinct from the scalar identity `kcbs_optimum_equality`. See `lean/Verify.lean:2165` and `lean/Verify.lean:2070`.
- **Scope and exposition:** Both docs identify the result as the rank-one case of Wu’s v1 Conjecture 2, extending Eq. (27), and leave higher rank and Eq. (20) open. They identify the bridge to `ComplexInnerSpace` as mathematical, not machine-checked. `PROOF.md` handles \(S=0\) before division, uses AM–GM on both complementary pairs, defines \(H_0\) as weighted adjacency rather than Gram, sets \(Q_i=0\) when \(P_i\psi=0\), uses `inf` over the open simplex, and clarifies that the qutrit identity survives embedding. The link at `README.md:57` resolves to the on-disk `codex_review.md`.
- **Numerics:** `python3 scripts/verify_numerical.py` exited 0. LP failures are asserted rather than skipped, and all four configurations reported `30/30` successes. Check `[5]` is documented as a sampled floating-point sanity check, not a global certificate. The documented sample counts and reported numerical values match the shipped run.

VERDICT: APPROVED
