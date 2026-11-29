# Disproof of Conjecture 28 (Period-8 Global Optimality on Signed Circulants $C_{8m}(1,2)$)

Standalone pure Lean 4 formalization + independent Python verification refuting **Conjecture 28 (Period-$8$ global optimality)** of Vaibhav Suvagiya, *"Parity families and signed spectra: kernel averaging, near-Ramanujan bounds, and exact circulant models"* (`arXiv:2607.17343v2`, September 22, 2026, **§12.3**), at **every single integer $m \ge 4$** (with the counterexample family proved to satisfy $\rho < r_*$ for all $m \ge 1$).

See [`DISPROOF.md`](DISPROOF.md) for the complete mathematical disproof (both the analytic Bloch proof and the exact pure-integer $10 \times 10$ KYP sum-of-squares certificate), and [`codex_review.md`](codex_review.md) for the independent adversarial peer review log.

---

## Core Finding

Conjecture 28 (§12.3) asserts that for every integer $m \ge 4$, $\min_\sigma \rho(A_\sigma) = r_*$ on $C_{8m}(1, 2)$, where $r_* \approx 2.793604493334841$ is the largest real root of $f(x) = x^4 - 2x^3 - 6x^2 + 12x - 4 = 0$, attained for $m \ge 4$ by the period-$8$ signing $\sigma^{(8)}_m$ of Theorem 26 (§12.2, which has Hamilton-cycle holonomy $\alpha = +1$).

Taking the **anti-periodic twist** $\tilde{\sigma}^{(8)}_m$ (preserving every consecutive triangle sign while reversing the Hamilton-cycle holonomy to $\alpha = -1$, obtained by negating the three edges $\{8m-1, 0\}$, $\{8m-2, 0\}$, $\{8m-1, 1\}$ crossing the cyclic cut) strictly beats $r_*$ for **every integer $m \ge 1$**:

$$\rho\bigl(A_{\tilde{\sigma}^{(8)}_m}\bigr) < r_* \qquad \forall m \ge 1.$$

At the smallest conjectured size $m = 4$ ($n = 32$), $\rho(A_{\tilde{\sigma}^{(8)}_4}) \approx 2.7842697993 < \frac{279}{100} < \frac{27936}{10000} < r_* < \frac{27937}{10000}$.

---

## Summary of Formally Verified Theorems (`lean/Disproof.lean`)

- **Zero external dependencies**: pure Lean 4 core (`leanprover/lean4:v4.36.0`), compiles directly with `lean -DwarningAsError=true lean/Disproof.lean` (no Mathlib required).
- **Zero `sorry`**, **zero `native_decide`**, **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`).
- **Formalization scope**: over any nontrivial linearly ordered commutative ring `OrdCommRing K` containing a root $r$ of $f$ with $5 \le 2r$, `lean/Disproof.lean` proves strict two-sided quadratic-form bounds and directly proves that every paired complex eigen-equation $Au = \alpha u - \beta w$, $Aw = \beta u + \alpha w$ with $(u, w) \ne (0, 0)$ forces $\beta = 0$ and $-r < \alpha < r$. Instantiating at $K = \mathbb{R}$ and equating the largest complex eigenvalue modulus with $\rho(A)$ uses standard finite-dimensional spectral theory.

| Theorem / Result | Scope | Method | Lean Name |
| :--- | :--- | :--- | :--- |
| Graph $C_{8m}(1,2)$ & valid $\{\pm 1\}$-signing | All $m \ge 1$ | Exact $4$-regularity & entrywise edge-sign verification | `circAdj_irrefl`, `circAdj_symm`, `circNbr_distinct`, `circAdj_iff_nbr`, `twistedMat_symm`, `twistedMat_valid_signing` |
| Exact anti-symmetry $\Phi^T A \Phi = -A$ | All $m \ge 1$ | Orthogonal signed shift $\Phi$ by $+4 \pmod{8m}$ | `applyPhi_normSq`, `applyPhi_quad_form` |
| Exact root localization of $f(x)$ | Any `OrdCommRing K` | Strict monotonicity on $[5/2,\infty)$ & integer bracket $27936 < 10000r < 27937$ | `fPoly_strictMono`, `fPoly_root_unique`, `fPoly_root_bracket`, `fPoly_root_gt_279_100` |
| **Main Theorem 1 (Universal All-$m$ Disproof)** | **All $m \ge 1$ (refutes every $m \ge 4$)** | Pure-integer $10 \times 10$ KYP $LDL^T$ in $\mathbb{Z}[X]/(f(X))$ + scaled `W5`/`Q5` telescoping + $\Phi$ | `disproof_conjecture_28_all_m` |
| **Main Theorem 2 (Concrete $n = 32$ Certificate)** | **$m = 4$ ($n = 32$)** | Sparse integer Gram factor $C_{32} C_{32}^T$ ($149$ nnz) + strictly diagonally dominant residual $R_{32}$ ($\min \text{margin} = 3443$) proving $-279 < 100\alpha < 279 < 100r$ | `disproof_n32_rational` |

---

## Reproducing Verification

### 1. Lean 4 Formal Proof (tested on Lean 4.36.0)
```bash
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Disproof.lean
```
Expected: exits with code `0`, zero errors, zero warnings, and `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` (or subsets thereof).

### 2. Independent Python Verification
```bash
python3 scripts/verify.py
```
Independently checks:
- Exact root brackets ($279/100 < 27936/10000 < r_* < 27937/10000$) and exact Bloch bounds at $x_0 = 68/25$;
- Exact entrywise support, $\{\pm 1\}$ signs, triangle-sign preservation, Hamilton-cycle holonomy, and numerical spectral radii $\rho(A_{\tilde{\sigma}^{(8)}_m}) < r_*$ for every $m = 1, 2, \dots, 32$;
- Exact orthogonal anti-symmetry $\Phi^T \Phi = I$ and $\Phi^T A_{\tilde{\sigma}^{(8)}_m} \Phi = -A_{\tilde{\sigma}^{(8)}_m}$ for every $m = 1, 2, \dots, 12$;
- Exact $10 \times 10$ $\mathbb{Z}[X]/(f(X))$ KYP identity, kernel annihilations, and interval positivity;
- Exact $n = 32$ pure-integer Gram-plus-residual certificate ($\min \text{margin} = 3443$, $149$ nonzeros) AND exact rational $LDL^T$ factorizations of both $\frac{279}{100}I_{32} - A_{\tilde{\sigma}^{(8)}_4}$ and $\frac{279}{100}I_{32} + A_{\tilde{\sigma}^{(8)}_4}$.
