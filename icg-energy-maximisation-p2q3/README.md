# Complete Proof & Lean 4 Formalisation of Roldán's Conjecture 1.3 (`arXiv:2604.09491`)

This repository contains a **complete mathematical proof** and a **zero-`sorry`, zero-`native_decide`, zero-dependency Lean 4 formal verification** of **Conjecture 1.3** from Diego Gerardo Roldán, *"Graph Energy Maximisation for Integral Circulant Graphs of Order $n = p^2 q^3$"* ([arXiv:2604.09491](https://arxiv.org/abs/2604.09491), April 10, 2026).

## Main Results

1. **Resolution & Strengthening of Conjecture 1.3 (`ICG_P2Q3.roldan_conjecture_1_3`, `ICG_P2Q3.conjecture_1_3_general`):**
   For **every** pair of distinct primes $(p, q)$ with $q \ge 3$ (in particular, all distinct odd primes as conjectured by Roldán, **and** $p = 2$ with any odd prime $q \ge 3$), the even-parity checkerboard divisor set
   $$\mathcal{D}^* = \{1,\, p^2,\, pq,\, q^2,\, p^2 q^2,\, p q^3\}$$
   is the **unique** maximiser of the graph energy $E(p^2 q^3, \mathcal{D})$ over all proper divisor sets $\mathcal{D} \subseteq \operatorname{div}(p^2 q^3) \setminus \{p^2 q^3\}$.

2. **Sharp Boundary & Complete Classification at $q = 2$ (`ICG_P2Q3.sharpness_q_eq_2`, `ICG_P2Q3.sharpness_q_eq_2_global_max`):**
   The oddness hypothesis $q \ge 3$ is strictly necessary: for every odd prime $p$ and $n = 8p^2$, $\mathcal{D}^*$ and $\mathcal{D}' = \{1, 2, 4, p^2, 2p^2, 4p^2, 8p\} \neq \mathcal{D}^*$ are the **exact two** global energy maximisers, both attaining $E_{\max}(8p^2) = 54p^2 - 80p + 40$ while having distinct vertex degrees $\lambda_0(\mathcal{D}') - \lambda_0(\mathcal{D}^*) = 2((p - 1)^2 + 1) > 0$ (hence non-cospectral and non-isomorphic).

3. **First-Principles Formalisation of Roldán's Theorems 1.1 & 1.2 (`ICG_P2Q3.theorem_1_1_kronecker`, `ICG_P2Q3.theorem_1_2_closed_form`):**
   Proved directly from first-principles definitions of primes, Euler's totient $\varphi$, the Möbius function $\mu$, the Ramanujan sum $c(j, m)$ (including its unique divisor-sum characterization $\sum_{d \mid m} c(j, d) = m \cdot \mathbf{1}_{m \mid j}$), and the direct $n$-term spectral sum $E(n, \mathcal{D}) = \sum_{j=0}^{n-1} |\sum_{d \in \mathcal{D}} c(j, n/d)|$.

## Proof Idea (Shifted-Monomial Matrix Decomposition)

Identify $\mathcal{D}$ with its $3 \times 4$ binary indicator matrix $X_{\mathcal{D}}$ ($X_{2,3} = 0$). Then $E(p^2 q^3, \mathcal{D}) = \|M_p(p)\, X_{\mathcal{D}}\, M_q(q)^T\|_1$ for symmetric weighted Ramanujan matrices $M_p(p), M_q(q)$. Substituting $p = x + 2$ and $q = y + 3$ ($x, y \ge 0$) expands $M_p(x+2) = \sum_{i=0}^2 x^i \alpha^{(i)}$ and $M_q(y+3) = \sum_{j=0}^3 y^j \beta^{(j)}$. By the triangle inequality,
$$E(p^2 q^3, \mathcal{D}) \le \sum_{i=0}^2 \sum_{j=0}^3 x^i y^j \, \bigl\|\alpha^{(i)} X_{\mathcal{D}} (\beta^{(j)})^T\bigr\|_1.$$
At $\mathcal{D}^*$, all $12$ coefficient matrices $\alpha^{(i)} X^* (\beta^{(j)})^T$ are globally sign-aligned with $(-1)^{a+b+1}$, making the inequality **exact**; simultaneously, every single one of the $12$ constant-matrix norms $\|\alpha^{(i)} X (\beta^{(j)})^T\|_1$ is **strictly uniquely maximised** at $X = X^*$ over all $2048$ binary matrices!

## Files

- [PROOF.md](PROOF.md) — Complete human-readable mathematical proof (including a 6-line hand proof for the leading $(2, 3)$ coefficient, all $12$ coefficient matrices, exact minimum gaps, and the $q = 2$ tie analysis).
- [lean/Proof.lean](lean/Proof.lean) — Self-contained Lean 4.36.0 formal proof (zero dependencies, zero `sorry`, zero `native_decide`).
- [scripts/verify.py](scripts/verify.py) — Independent Python verification (direct DFT adjacency eigenvalues, Roldán's Table 3, all $12$ shifted-monomial matrices, $q = 2$ global-max bounds and weighted eigenvalue multisets, and extreme prime-pair stress tests).
- [codex_review.md](codex_review.md) — Independent adversarial peer review audit.

## How to Verify

```bash
# 1. Verify the Lean 4 proof (pure Lean 4 core, no Mathlib needed)
lean lean/Proof.lean

# 2. Run the independent Python verification script
python3 scripts/verify.py
```
