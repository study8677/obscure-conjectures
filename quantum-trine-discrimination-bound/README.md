# Proof of Conjecture 6.3 (The Trine Bound)

Complete resolution of **Conjecture 6.3 (The Trine Bound)** from:

> Mihály Weiner, *"Classical, quantum, and general probabilistic state-discrimination profiles"*, [`arXiv:2609.17920v1`](https://arxiv.org/abs/2609.17920v1) (September 15, 2026).

This repository pairs a **Lean 4 machine-checked universal algebraic NC-SOS theorem** ([`lean/`](lean/)) with a **handwritten finite-dimensional quantum-information reduction** ([`PROOF.md`](PROOF.md), Section 2).

## Main Result

**Theorem (Conjecture 6.3 — Proved).** For every finite Hilbert-space dimension $d \ge 1$ and every triple of quantum states $(\rho_1, \rho_2, \rho_3) \in \mathcal{D}_d^3$,
$$
\beta(\rho_1, \rho_2, \rho_3) := F(123) - F(12) - F(13) - F(23) \;\le\; \frac{3\sqrt{3}}{2} - 2 \;\approx\; 0.598076211353316.
$$
Hence the dimension-unrestricted quantum supremum is exactly $\beta_{\mathrm{Q}} = \beta_{\mathrm{tr}} = \frac{3\sqrt{3}}{2} - 2$.

**Bonus Corollary (Homogeneous Prior-Weighted Trine Bound).** For arbitrary nonnegative priors $w = (w_1, w_2, w_3) \in \mathbb{R}_+^3$, Weiner's homogeneous prior-weighted error $E_\rho(w)$ (Eq. (62)) and nonclassicality witness $B_w := E_\rho(w) - E_\rho(w_{12}) - E_\rho(w_{13}) - E_\rho(w_{23})$ (Eq. (63)) satisfy
$$
B_w \;\le\; \left(\frac{\sqrt{3}}{2} - \frac{2}{3}\right)(w_1 + w_2 + w_3) = \frac{\beta_{\mathrm{tr}}}{3}(w_1 + w_2 + w_3).
$$
The coefficient $\beta_{\mathrm{tr}}/3 = \sqrt{3}/2 - 2/3$ is sharp as a single homogeneous constant valid over all priors $w \in \mathbb{R}_+^3$ (attained at equal priors $w = (1, 1, 1)$ by the qubit trine; sharpness is not claimed for every fixed unequal prior).

## Proof Method and Scope

1. **Universal Algebraic NC-SOS Theorem (formally verified in Lean 4):** In any unital associative real $*$-algebra $\mathcal{A}$ (including $M_d(\mathbb{C})$ viewed as a real $*$-algebra, or any unital $C^*$-algebra) equipped with **supplied** self-adjoint involutions $a, b, c \in \mathcal{A}$ ($a^* = a, b^* = b, c^* = c$, $a^2 = b^2 = c^2 = \mathbb{I}$), an explicit degree-$4$ $*$-polynomial $M_1(a, b, c) \in \frac{1}{1296}\mathbb{Z}[\sqrt{3}][\mathbb{Z}_2 * \mathbb{Z}_2 * \mathbb{Z}_2]$ ($41$ nonzero reduced words) and its cyclic shifts $M_2 = M_1(c, -a, -b)$, $M_3 = M_1(-b, -c, a)$ satisfy:
   - **Exact partition of unity:** $1296(M_1 + M_2 + M_3) = 1296\,\mathbb{I}$ identically across all $46$ reduced words of length $\le 4$ in $\mathbb{Z}_2 * \mathbb{Z}_2 * \mathbb{Z}_2$.
   - **Exact Hermitian sum-of-squares positivity:** $M_1, M_2, M_3$ are positive $\mathbb{Q}(\sqrt{3})$-linear combinations of $X^* X$. The $4 \times 4$ even Gram block $\widetilde{A}_1$ is certified via exact fraction-free Bareiss $LDL^T$ over $\mathbb{Z}[\sqrt{3}]$, while the $3 \times 3$ odd Gram block $\widetilde{B}_1$ is certified via a direct $3$-term rank-one decomposition over $\mathbb{Z}[\sqrt{3}]$.
   - **Exact margin sum of squares:** $M_1 - \frac{1}{2}\bigl(a + b - (\sqrt{3} - \frac{4}{3})\mathbb{I}\bigr) = S_1$ (and cyclically for $M_2, M_3$) is certified analogously by an exact $4 \times 4$ Bareiss $LDL^T$ decomposition for the even block $\widetilde{A}_2$ and a direct $3$-term rank-one decomposition for the odd block $\widetilde{B}_2$.
2. **Finite-Dimensional Quantum-Information Reduction (handwritten in [`PROOF.md`](PROOF.md), Section 2):** Viewing $M_d(\mathbb{C})$ as a real $*$-algebra, for any density matrices $(\rho_1, \rho_2, \rho_3)$ and weights $w_i \ge 0$ ($A_i = w_i \rho_i$), we choose the pairwise spectral sign involutions $a = W(A_1 - A_2)$, $b = W(A_1 - A_3)$, $c = W(A_2 - A_3)$ (with $+1$ on the kernel) and positive linear functionals $\psi_i(X) = \operatorname{Re}\operatorname{Tr}(A_i X)$. Matrix positivity $M_i \ge 0$ follows from self-adjointness and evaluation on rank-one functionals $\varphi_{|v\rangle\langle v|}(X) = \operatorname{Re}\langle v, X v\rangle$, so $(M_1, M_2, M_3)$ is a valid POVM giving $\mathsf{S}_\rho(w) \ge \sum_i \psi_i(M_i)$ and hence Corollary 3 and Conjecture 6.3.
   - *Infinite-dimensional note:* The same in-algebra reduction applies to normal states on any **von Neumann algebra** ($W^*$-algebra, e.g. $\mathcal{B}(\mathcal{H})$), where spectral projections lie inside the algebra. In a general unital $C^*$-algebra (such as $C([-1,1])$), optimal Helstrom sign involutions need not belong to the algebra itself, so an in-algebra reduction requires passing to the enveloping von Neumann algebra $\mathcal{A}^{**}$ (see [`PROOF.md`](PROOF.md), Section 1).

## Repository Layout

- [`PROOF.md`](PROOF.md) — Complete, self-contained mathematical proof with all explicit Gram blocks, $41$-term expansion, exact Bareiss factor rows and minors, direct $3$-term odd-block decompositions, handwritten finite-dimensional reduction, and Lean-vs-prose verification boundary.
- [`lean/`](lean/) — Standalone pure Lean 4 formalization of the universal algebraic NC-SOS theorem (`leanprover/lean4:v4.36.0`, zero Mathlib, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`):
  - [`lean/TrineBound/Z3.lean`](lean/TrineBound/Z3.lean) — Exact ring $\mathbb{Z}[\sqrt{3}]$, decidable positivity `Z3.isPos`, and soundness into any `OrderedRingWithSqrt3`.
  - [`lean/TrineBound/FreeGroup.lean`](lean/TrineBound/FreeGroup.lean) — Free product $\mathbb{Z}_2 * \mathbb{Z}_2 * \mathbb{Z}_2$, canonical normal form of $\mathbb{Z}[\sqrt{3}]$-polynomials, cyclic $*$-automorphism $\sigma$, and evaluation into any unital real `StarAlgebra`.
  - [`lean/TrineBound/Certificate.lean`](lean/TrineBound/Certificate.lean) — Explicit $4 \times 4$ and $3 \times 3$ Gram blocks, $41$-term canonical polynomials, and kernel `decide` proofs of all polynomial, Bareiss, and $3$-term SOS identities.
  - [`lean/TrineBound/Main.lean`](lean/TrineBound/Main.lean) — Universal operator/functional theorems `universal_trine_povm`, `prior_weighted_trine_bound`, and `conjecture_6_3_trine_bound` for supplied self-adjoint involutions and positive linear functionals.
- [`scripts/verify.py`](scripts/verify.py) — Independent Python verifier checking all exact $\mathbb{Z}[\sqrt{3}]$ polynomial and SOS identities (zero floating point) plus floating-point concrete matrix sanity checks: evaluates the feasible witness upper bound $T_w - S_{\mathrm{POVM}}$ ($\ge$ true $B_w / \beta$, **not the exact SDP optimum**), POVM partition residual, and POVM/margin eigenvalues on the qubit trine (matches analytic $3\sqrt{3}/2 - 2 = 0.598076211353316$ within floating-point tolerance), orthogonal qutrits (true $\beta = 0$), classical vertex $M$ (true $\beta = 0$), Weiner Section 8 example (unweighted and $w = (10, 1, 1)$), and 350 random complex density-matrix triples across $d \in [2, 3, 4, 5, 6, 7, 8]$ (50/dim, ranks $1 \dots d$ incl. rank-1, unweighted & weighted).
- [`codex_review.md`](codex_review.md) — Adversarial peer review report.

## Verification

### Lean 4 (from clean build)
```bash
cd lean
lake clean && lake build
```
All 12 build jobs succeed with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, and only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

### Python independent check
```bash
python3 scripts/verify.py
```
Expected summary for Part 2 (concrete matrix sanity checks; note that $T_w - S_{\mathrm{POVM}}$ is the feasible witness upper bound $\ge$ true $B_w / \beta$, not the exact SDP optimum):
- Qubit trine: witness upper bound `T - S_POVM = 0.598076211353316` (matches analytic `3*sqrt(3)/2 - 2 = 0.598076211353316` within floating-point tolerance)
- Orthogonal qutrits (`true beta = 0`): witness `T - S_POVM = 0.488485587687 <= 0.598076211353`
- Classical vertex `M` (`true beta = 0`): witness `T - S_POVM = 0.036906637867 <= 0.598076211353`
- Weiner Sec. 8: unweighted `0.355096359983 <= 0.598076211353`; `w=(10,1,1)` `1.903725353279 <= 2.392304845413`
- 350 random complex density-matrix triples across `d in [2, 3, 4, 5, 6, 7, 8]` (50/dim, ranks `1..d` incl. rank-1, unweighted & weighted): `max ||M1+M2+M3 - I|| = 1.530e-15`, `min eig(M_i) = +1.376155e-04`, `min eig(S_i) = +2.901597e-04`, `max (witness_unw - btr) = -9.343319e-02 <= 0`, `max (witness_w - bound_w) = -4.325170e-02 <= 0`.
