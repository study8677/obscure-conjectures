# Codex CLI Adversarial Peer Review — arXiv:2609.17920v1 Conjecture 6.3 (Quantum Trine Bound)

## Round 1 (Full 5-Module Lean 4, Axiom, NC-SOS Certificate & Literature Audit)

**Review Summary**

The exact noncommutative SOS certificate passes, and the handwritten deduction of Weiner’s finite-dimensional conjecture and the prior-weighted bound is sound. All five Lean files pass strict checking, and the recursive axiom audit is clean. **Revision is needed because the documentation overstates what Lean verifies and what the proof establishes for arbitrary unital C\*-algebras.** I found no counterexample to the finite-dimensional result or defect in its certificate.

**Required Revisions**
- **High — Distinguish the Lean theorem from the matrix theorem.** `README.md:3` calls this a standalone Lean formalization of Conjecture 6.3. In `lean/TrineBound/Main.lean:503`, `lean/TrineBound/Main.lean:527`, and `lean/TrineBound/Main.lean:624`, Lean proves the universal certificate and inequalities for supplied selfadjoint involutions and positive functionals. It does not construct the complex matrix model, prove Helstrom optimality, or formalize the discrimination optima and their relation to \(\beta\) and \(B_w\). The specialization is valid and nonvacuous: use real scalars, complex matrices as a real \(*\)-algebra, spectral sign with \(+1\) on the kernel, and \(\psi_i(X)=\operatorname{Re}\operatorname{Tr}(w_i\rho_iX)\). The weighted theorem uses \(\psi_i(I)\) as the weight, which is nonnegative by positivity on \(I^*I\). The SOS identities make the outputs selfadjoint, and rank-one positive functionals detect their matrix positivity. Document this as a **Lean-verified algebraic theorem with a handwritten quantum-information reduction**, or formalize the bridge.
- **High — Qualify the arbitrary C\*-algebra claim.** `PROOF.md:5` and `README.md:22` go beyond the matrix proof. The SOS theorem applies to any unital C\*-algebra **given** the required involutions, but optimal Helstrom involutions need not belong to that algebra. For example, in \(C([-1,1])\), the states with densities \((1+x)/2\) and \((1-x)/2\) have difference of norm \(1\), while every selfadjoint involution is constant \(\pm1\) and pairs to zero with their difference. This is not a counterexample to the bound; it is a counterexample to an unqualified in-algebra Helstrom reduction. Narrow the claim or give a bidual or approximation argument and justify the passage back to the original POVM optimization.
- **Medium — Make the written certificate independently reproducible.** `PROOF.md:227` checks the odd blocks by direct rank-one decompositions; the even blocks use fraction-free LDLᵀ. Correct the description in `README.md:27`. In `PROOF.md:236`, give the factor rows or the recurrence that produces them, or explicitly use the displayed leading minors, Sylvester’s criterion, and the resulting Gram-to-SOS argument. Distinguish the denominator-cleared identities over \(\mathbb Z[\sqrt3]\) from the positive SOS weights over \(\mathbb Q(\sqrt3)\).

**Literature Fidelity**
- I checked arXiv:2609.17920v1, dated September 15, 2026. The definitions in `PROOF.md:11` agree with Weiner: \(F(123)=3-S_{\mathrm{opt}}\), where \(S_{\mathrm{opt}}\) is the maximum unweighted total success over three-outcome POVMs, and \(F(ij)=1-\tfrac12\|\rho_i-\rho_j\|_1\) for each of \(12,13,23\). Thus \(\beta=F(123)-F(12)-F(13)-F(23)=\tfrac12\sum_{i<j}\|\rho_i-\rho_j\|_1-S_{\mathrm{opt}}\). Conjecture 6.3 is the stated upper bound \(3\sqrt3/2-2\) for arbitrary finite-dimensional density-matrix triples, not just pure or qubit states. citeturn1view0turn4view1turn3view0
- \(E_\rho(w)=\sum_iw_i-\max_{\{M_i\}}\sum_iw_i\operatorname{Tr}(\rho_iM_i)\) is Eq. **(62)**; \(B_w=E_\rho(w)-E_\rho(w_{12})-E_\rho(w_{13})-E_\rho(w_{23})\), with omitted weights set to zero, is Eq. **(63)**, not Eq. (44) as cited in `PROOF.md:52`. At \(w=(1,1,1)\), \(B_w=\beta\). The coefficient is sharp as a **single homogeneous coefficient valid for all priors**; that does not assert sharpness at each fixed prior. citeturn4view0turn3view0

**Exact Certificate**
- `lean/TrineBound/Z3.lean:42` and `lean/TrineBound/FreeGroup.lean:93` supply the coefficient-order and involution-evaluation machinery. In `lean/TrineBound/Certificate.lean:257`, the normalized expansions, partition \(1296(M_1+M_2+M_3)=1296I\), and first margin identity are checked by kernel reduction. Comparing all 46 reduced words through degree four is exhaustive; \(M_1\) has 41 nonzero words.
- I independently recomputed the leading principal minors of all four Gram blocks in exact integer-pair arithmetic. All were strictly positive, and the printed squares in `PROOF.md:236` check out. The exact decompositions establish positivity of \(M_1,S_1\). The signed substitution \(\sigma(a,b,c)=(c,-a,-b)\) is a \(*\)-automorphism with \(\sigma^2(a,b,c)=(-b,-c,a)\) and \(\sigma^3=1\). It transports both certificates to the other two outcomes, proving positivity of all six polynomials. See `lean/TrineBound/Certificate.lean:367` and `PROOF.md:122`.
- The weighted deduction in `PROOF.md:79` has the correct signs and normalization. Setting \(A_i=w_i\rho_i\) and summing the margin inequalities gives a feasible POVM score of at least \(\tfrac12\sum_{i<j}\|A_i-A_j\|_1-(\sqrt3/2-2/3)\sum_iw_i\). Subtracting the **optimal** score from the pairwise trace-norm sum gives the claimed bound on \(B_w\), including zero weights. Equal weights give Conjecture 6.3. For the qubit trine, each half trace distance is \(\sqrt3/2\); the optimal total score is \(2\), attained by \(M_i=2\rho_i/3\) and upper-bounded by \(\rho_i\le I\).

**Build and Axioms**
- `(cd lean && lake build)` exited **0**: **12 jobs**. This was not a cache-cleared rebuild. Separate `lake env lean -DwarningAsError=true` checks exited **0 with zero errors and zero warnings** for `lean/TrineBound.lean` and all four submodules.
- I recursively collected axioms for **all 556 declarations** attributed to the five modules, including generated declarations, not just the headline theorems:

| Module | Declarations | Recursive axiom union |
|---|---:|---|
| `TrineBound.Z3` | 156 | `propext`, `Classical.choice`, `Quot.sound` |
| `TrineBound.FreeGroup` | 229 | `propext`, `Quot.sound` |
| `TrineBound.Certificate` | 67 | `propext` |
| `TrineBound.Main` | 104 | `propext`, `Classical.choice`, `Quot.sound` |
| `TrineBound` | 0 | None; imports only |

- No `sorryAx` or `Lean.ofReduceBool` appeared in any recursive dependency set; no `native_decide` appeared in the sources. `lean/lean-toolchain:1` pins Lean 4.36.0; `lean/lakefile.toml:1` sets the library and strict warning flag; `lean/TrineBound.lean:1` imports the four submodules. I also inspected the extra `lean/lake-manifest.json:1`, which lists no package dependencies.

**Python and Links**
- `python3 scripts/verify.py` exited **0**. The Gram checks, partition, and first-margin identity use exact arithmetic. The fixture and random matrix tests are floating-point checks of a **feasible witness**, not optimizations: `scripts/verify.py:333` reports \(T_w-S_{\mathrm{POVM}}\), an upper bound on the actual functional. For example, the orthogonal-qutrit witness reports `0.488485587687` even though its true \(\beta\) is zero. The trine’s `0.598076211353316` agrees with the analytic result, but the script’s `(exact!)` label describes a tolerance check, not an exact matrix calculation (`scripts/verify.py:373`).
- The 300 random trials ran 50 each in dimensions **2, 3, 4, 5, and 6, and 8**. There were no dimension-7 trials, and rank-one samples were allowed. Correct `README.md:39` and the script’s summary at `scripts/verify.py:424`. The run reported maximum partition residual `1.482e-15`, minimum POVM eigenvalue `1.376155e-04`, and negative maximum witness slack in both the unweighted and weighted tests. Those tests do not separately check margin eigenvalues; the exact SOS certificate establishes margin positivity.
- All local links actually present in `README.md:33` resolve, as does the Lean link in `PROOF.md:266`. There is **no `codex_review.md` file or link** in the audited checkout; add both if that report is intended to ship. The arXiv identifier in the README is plain text.

VERDICT: NEEDS_REVISION

---

## Round 2 (Post-Revision Verification)

**Round 2 Sign-off**
- **Proof boundary verified.** `README.md:23` and `PROOF.md:72` distinguish the Lean-verified universal NC-SOS theorem from the handwritten matrix reduction: \(M_d(\mathbb C)\) as a real \(*\)-algebra, spectral signs with \(+1\) on the kernel, \(\psi_i(X)=\operatorname{Re}\operatorname{Tr}(w_i\rho_iX)\), rank-one detection of \(M_i\ge0\), and the passage from the feasible POVM score to \(B_w\) and \(\beta\).
- **Scope and reproducibility verified.** `PROOF.md:67` qualifies the finite-dimensional results with a normal-state von Neumann extension and explains the supplied-involution requirement, the bidual route, and the \(C([-1,1])\) obstruction. `PROOF.md:267` gives exact Bareiss factor rows, the recurrence, and Sylvester minors for the even \(4\times4\) blocks, distinct from the direct three-term odd \(3\times3\) decompositions. It separates denominator-cleared \(\mathbb Z[\sqrt3]\) identities from \(\mathbb Q(\sqrt3)\) SOS weights.
- **Citations and links verified locally.** The docs use Weiner Eqs. (62) and (63) and state sharpness as one homogeneous constant over all priors, not at every fixed prior. `README.md:5` links `arXiv:2609.17920v1`, and `README.md:41` links the existing `codex_review.md`.
- **Both commands exited 0.** `(cd lean && lake build)` reported 12 successful jobs. `python3 scripts/verify.py` passed the exact certificate and 350 random triples across \(d=2,3,4,5,6,7,8\), including rank-one cases and weighted and unweighted checks of both \(M_i\) and \(S_i\) eigenvalues. The script labels \(T_w-S_{\mathrm{POVM}}\) a feasible witness upper bound, not the exact SDP optimum, and says the trine agrees with the analytic value within floating-point tolerance.
- **Remaining documentation gap:** `README.md:40` agrees with the script in substance but does not match it verbatim. It paraphrases the trial summary and omits both the explicit “not the exact SDP optimum” caveat and the trine tolerance wording. Copy the corresponding lines from `scripts/verify.py:375` into the README verification section.

VERDICT: NEEDS_REVISION

---

## Round 3 (Final Sign-Off)

**Round 3 Sign-Off**
- `README.md:40` and `README.md:56` explicitly state that \(T_w-S_{\mathrm{POVM}}\) is a feasible witness upper bound (≥ true \(B_w/\beta\)), not the exact SDP optimum.
- `README.md:57` states that the trine result matches analytic `3*sqrt(3)/2 - 2 = 0.598076211353316` within floating-point tolerance. All documented Part 2 values match the actual output of `python3 scripts/verify.py`.
- `codex_review.md` exists on disk and is linked from `README.md:41`.

No web searches or Lean rebuilds were performed.

VERDICT: APPROVED
