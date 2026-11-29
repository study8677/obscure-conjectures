# Resolution of the Midpoint Qubit Entanglement Distribution Conjecture (arXiv:2506.06089)

This repository contains a **complete mathematical proof** of the main open conjecture of Masajada, Fellous-Asiani, and Streltsov (*Optimizing entanglement distribution via noisy quantum channels*, *Phys. Rev. A* **113**, 052414 (2026); [arXiv:2506.06089](https://arxiv.org/abs/2506.06089)), together with a **machine-verified disproof** of the quantitative negativity strengthening of the conjecture.

## Summary of Main Results

1. **Main Open Conjecture (Qualitative Entanglement Distribution, Eq. (6) of arXiv:2506.06089) — PROVED (TRUE):**
   For **all** single-qubit CPTP channels $\Lambda_1, \Lambda_2$ (of arbitrary Kraus rank $1, 2, 3,$ or $4$, with **zero** measure-zero exceptions) and **any** intermediate CP filter $\widetilde{\Lambda}$:
   $$\Lambda_2 \circ \widetilde{\Lambda} \circ \Lambda_1 \text{ is not entanglement-breaking (EB)} \implies \Lambda_1 \otimes \Lambda_2 \text{ is not entanglement-annihilating (EA)}.$$
   - Previously proved in arXiv:2506.06089 only for unital $\Lambda_1$ (Proposition 1) and for Kraus rank $\le 3$ outside a measure-zero set (Propositions 3–4), where the fixed-Kraus equation $A K_i B = K_i^T$ becomes overdetermined at Kraus rank 4.
   - Our proof establishes the **Universal Transposition-Simulation Lemma**: for *every* non-EB qubit CP map $\Lambda_1$ (any rank $1\text{–}4$), there exist invertible $M, N \in GL(2, \mathbb{C})$ such that $\Lambda_1^T(\rho) = M\,\Lambda_1(N\rho N^\dagger)\,M^\dagger$, via a self-contained four-case classification (Cases A–D) incorporating the $U(r)$ Kraus freedom at the Choi-matrix level.

2. **Quantitative Negativity Midpoint Inequality — DISPROVED (FALSE):**
   In contrast to the qualitative theorem, the quantitative inequality
   $$\max_{\rho} \mathcal{N}\!\left((\Lambda \otimes \Lambda)(\rho)\right) \ge \max_{\rho} \mathcal{N}\!\left((\mathrm{id} \otimes \Lambda^2)(\rho)\right)$$
   **fails strictly**, even for **identical** standard single-qubit $T_1/T_2$ amplitude-damping + dephasing channels $\Lambda_{\gamma,\eta}$ (Kraus rank 3 for $0 < \eta < \sqrt{1-\gamma}$; Kraus rank 2 on the boundary $\eta = \sqrt{1-\gamma}$ where $K_2 = 0$):
   - **Flagship exact rational counterexample (rigorously certified)** at $(\gamma, \eta) = (\frac{1}{4}, \frac{1}{2})$ (Kraus rank 3):
     $$\max_{\rho}\mathcal{N}\!\left((\mathrm{id} \otimes \Lambda_{1/4,1/2}^2)(\rho)\right) \;\ge\; \mathcal{N}\!\left((\mathrm{id} \otimes \Lambda_{1/4,1/2}^2)(|\hat\psi_{\text{end}}\rangle\langle\hat\psi_{\text{end}}|)\right) = \frac{1}{15} \;>\; \frac{1}{16} = \max_{\rho}\mathcal{N}\!\left((\Lambda_{1/4,1/2}\otimes\Lambda_{1/4,1/2})(\rho)\right),$$
     with $|\hat\psi_{\text{end}}\rangle = \sqrt{\frac{11}{15}}|00\rangle + \sqrt{\frac{4}{15}}|11\rangle$, yielding a rigorously certified separation $\max_\rho \mathcal{N}_{\text{end}} - \max_\rho \mathcal{N}_{\text{mid}} \ge \frac{1}{240}$. The unrestricted midpoint upper bound $\frac{1}{16}$ is certified by an explicit **21-term integer complex sum-of-squares dual SDP certificate** formally verified in standalone Lean 4 (`lean/Verify.lean`), coupled with the standard two-qubit single-negative-eigenvalue bridge proved analytically in `PROOF.md`.
   - **Aligned-family asymptotic $2\times$ regime & numerical SDP evidence:** Within the aligned input family $|\psi_u\rangle = \sqrt{1-u}|00\rangle + \sqrt{u}|11\rangle$, for every $\gamma \in (0, \frac{2}{3})$ the exact aligned ratio satisfies $\lim_{\eta \to 0^+} \mathcal{N}_{\text{end}}^{\text{aligned}}/\mathcal{N}_{\text{mid}}^{\text{aligned}} = \frac{4(1-\gamma)}{2-\gamma} \in (1, 2)$. At tested parameter points, floating-point primal-dual ADMM SDP evidence (NumPy, without interval-arithmetic certification) corroborates that the unrestricted midpoint maximum matches $\mathcal{N}_{\text{mid}}^{\text{aligned}}$ (e.g., $\mathcal{N}_{\text{end}}^{\text{aligned}}/\text{SDP\_UB}_{\text{num}} = 1.9273\times$ at $(\gamma,\eta)=(0.05,0.02)$).
   - **Distinct channels (Section III.1 of arXiv:2506.06089 — numerical SDP evidence):** For $\Lambda_1 = \Lambda^{\text{Depol}}_p$ and $\Lambda_2 = \Lambda^{\text{AD}}_\gamma$, numerical primal-dual ADMM SDP evidence (floating-point NumPy) paired with an aligned-state grid search over $|\psi_c\rangle = \sqrt{c}|00\rangle + \sqrt{1-c}|11\rangle$ indicates that $\mathrm{id}\otimes(\Lambda^{\text{AD}}_\gamma\circ\Lambda^{\text{Depol}}_p)$ also beats $\Lambda^{\text{Depol}}_p\otimes\Lambda^{\text{AD}}_\gamma$ (e.g., $1.2065\times$ at $(p,\gamma)=(0.25,0.98)$).

3. **External Exploratory Observations (not bundled in `scripts/verify_all.py`):**
   During preliminary investigation (outside the bundled verification script), no counterexamples were observed for quantitative concurrence ($\max_\psi C_{\text{mid}} \ge \max_\psi C_{\text{end}}$), Numerical Conjecture 6 (Eq. (21) of arXiv:2506.06089), or Numerical Conjecture 8 (GAD $\otimes$ GAD); notably, our proof of Theorem 1 (Eq. (6)) bypasses Eq. (21) completely.

## Repository Structure

- [`PROOF.md`](PROOF.md): Complete self-contained mathematical proof of Theorem 1 (Cases A–D), complete analytical + exact dual-SDP disproof of the quantitative negativity inequality (Theorem 2), and explicit Lean 4 / analytical / numerical verification scope table.
- [`lean/Verify.lean`](lean/Verify.lean): Standalone pure Lean 4 (v4.36.0, zero external dependencies, zero `sorry`, zero `native_decide`, standard axioms only) formally verifying:
  - 9 algebraic core identities for Theorem 1: `swap4_sq`, `swap_kron_comm`, `swap_filter_reduction`, `caseA_bell_diagonal_swap_invariant`, `caseB_triangular_elimination`, `caseB_jordan_swap_identity`, `caseC_two_roots_swap_invariant`, `caseC_double_root_swap_invariant`, `caseD_rank1_swap_invariant`.
  - Exact integer dual-SDP and universal quadratic inequalities for Theorem 2 at $(\gamma,\eta)=(\frac{1}{4},\frac{1}{2})$: `dual_sdp_matrix_identity`, `dual_sdp_weights_pos`, `midpoint_exact_sos_identity`, `midpoint_universal_lower_bound`, `endpoint_exact_witness`, `strict_quantitative_disproof`.
- [`scripts/verify_all.py`](scripts/verify_all.py): Reproducible Python verification script (NumPy only) testing:
  1. The Universal Transposition-Simulation Lemma on 100 random rank-4 non-unital CPTP channels and 20 synthetic rank-3 product-kernel PSD Choi matrices.
  2. Exact $16\times 16$ integer dual-SDP matrix decomposition check for $\Lambda_{1/4,1/2}$, plus 50 random floating-point evaluations of the 21-term complex SOS identity (the universal SOS identity itself is formally proved in `lean/Verify.lean`).
  3. Numerical floating-point primal-dual ADMM SDP evidence for the general-$(\gamma,\eta)$ parameter sweep and the Depol–AD examples.
- [`codex_review.md`](codex_review.md): Independent adversarial peer-review log.

## How to Reproduce

### 1. Lean 4 Verification (requires Lean 4.36+, no Mathlib needed)
```bash
lean lean/Verify.lean
```
Expected output: exit code `0`, zero warnings/errors, all 15 `#print axioms` lines depend only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, or fewer).

### 2. Python Numerical Verification (requires `numpy`)
```bash
python3 scripts/verify_all.py
```
