# Disproof of Conjecture 28 (Period-8 Global Optimality on Signed Circulants $C_{8m}(1,2)$)

## 1. Target Conjecture and Source

We refute **Conjecture 28 (Period-$8$ global optimality)** from:

> Vaibhav Suvagiya, *"Parity families and signed spectra: kernel averaging, near-Ramanujan bounds, and exact circulant models"*, `arXiv:2607.17343v2` (September 22, 2026), **§12.3**.

### Definitions and Statement (Paraphrased from §2 and §12.1–12.3)

- For $n \ge 5$, the $4$-regular undirected circulant graph $C_n(1,2)$ has vertex set $\mathbb{Z}_n$ and edges at cyclic offsets $\pm 1$ and $\pm 2$, i.e., step-$1$ edges $\{i, i+1\}$ and step-$2$ edges $\{i, i+2\}$ ($i \in \mathbb{Z}_n$).
- A **signing** assigns a sign $\sigma_e \in \{\pm 1\}$ to each undirected edge $e \in E(C_n(1,2))$, yielding the real symmetric signed adjacency matrix $A_\sigma$ with $(A_\sigma)_{uv} = \sigma_{\{u,v\}}$ on edges and $0$ on non-edges, and spectral radius $\rho(A_\sigma) = \max_i |\lambda_i(A_\sigma)|$.
- In **Theorem 26** (§12.2), for $n = 8m$ with $m \ge 4$, the author defines the period-$8$ signing $\sigma^{(8)}_m$ on $C_{8m}(1,2)$ by assigning $+1$ to every step-$1$ edge and repeating the period-$8$ pattern
  $$p = (+1,\; +1,\; -1,\; +1,\; -1,\; -1,\; +1,\; -1)$$
  on the step-$2$ edges $m$ times, and proves $\rho(A_{\sigma^{(8)}_m}) = r_* < \rho_-(n) = 2\sqrt{\cos^2(\pi/n)+\cos^2(2\pi/n)}$, where $r_* \approx 2.793604493334841$ is the largest real root of
  $$f(x) = x^4 - 2x^3 - 6x^2 + 12x - 4 = 0.$$
  *(Note: the paper's Theorem 26 states the untwisted result for $m \ge 4$, where $r_* < \rho_-(8m)$; our twisted counterexample family below is defined and proved to satisfy $\rho < r_*$ for all $m \ge 1$, which in particular refutes Conjecture 28 at every $m \ge 4$.)*

### Conjecture 28 (Period-$8$ Global Optimality, §12.3)

> For every integer $m \ge 4$,
> $$\min_\sigma \rho(A_\sigma) = r_* \qquad \text{on } C_{8m}(1,2),$$
> where $r_*$ is the largest real root of $x^4 - 2x^3 - 6x^2 + 12x - 4 = 0$.

---

## 2. Main Refutation Result

**Theorem (Universal Disproof of Conjecture 28 for Every $m \ge 4$).**  
*For **every** integer $m \ge 1$ — and in particular for **every** $m \ge 4$ — there exists an explicit signing $\tilde{\sigma}^{(8)}_m$ on $C_{8m}(1,2)$ whose signed adjacency matrix $A_{\tilde{\sigma}^{(8)}_m}$ satisfies*
$$\rho\bigl(A_{\tilde{\sigma}^{(8)}_m}\bigr) < r_*.$$
*Consequently, Conjecture 28 is **false at every single value of $m \ge 4$**.*

*Specifically, at the smallest conjectured size $m = 4$ ($n = 32$),*
$$\rho\bigl(A_{\tilde{\sigma}^{(8)}_4}\bigr) \approx 2.784269799307555 < \frac{279}{100} < \frac{27936}{10000} < r_* < \frac{27937}{10000}.$$

---

## 3. Construction: Anti-Periodic Twist of the Period-8 Signing

Let $m \ge 1$, $n = 8m$, and $p = (+1,+1,-1,+1,-1,-1,+1,-1)$. Define the signing $\tilde{\sigma}^{(8)}_m$ on $C_{8m}(1,2)$ by keeping the exact same sign product $\tau_i = p_{i\bmod 8}$ on every consecutive triangle $T_i = (i, i+1, i+2)$ as $\sigma^{(8)}_m$, while reversing the step-$1$ Hamilton-cycle holonomy from $\alpha = +1$ to $\alpha = -1$. Concretely, negate the three undirected edges crossing the cyclic cut between vertex $n-1$ and vertex $0$:

- **Step-$1$ edges $\{i, i+1 \pmod n\}$:**
  $$\tilde{\sigma}^{(8)}_m(\{i, i+1\}) = \begin{cases} +1 & \text{if } 0 \le i \le 8m - 2, \\ -1 & \text{if } i = 8m - 1. \end{cases}$$
- **Step-$2$ edges $\{i, i+2 \pmod n\}$:**
  $$\tilde{\sigma}^{(8)}_m(\{i, i+2\}) = \begin{cases} p_{i \bmod 8} & \text{if } 0 \le i \le 8m - 3, \\ -p_{i \bmod 8} & \text{if } i \in \{8m - 2,\; 8m - 1\}. \end{cases}$$

Every triangle $T_i$ crosses the cut either $0$ times (for $0 \le i \le 8m-3$) or $2$ times (for $i = 8m-2$ and $i = 8m-1$), so every triangle sign is preserved, while the step-$1$ Hamilton cycle crosses the cut once, reversing its holonomy to $\alpha = -1$.

### Exact Anti-Symmetry $\Phi^T A_{\tilde{\sigma}^{(8)}_m} \Phi = -A_{\tilde{\sigma}^{(8)}_m}$

Notice that $p_{(i+4)\bmod 8} = -p_{i\bmod 8}$ for all $i$. Define the orthogonal signed shift $\Phi \in O(8m)$ by
$$(\Phi v)_i = (-1)^i \cdot \begin{cases} +v_{i+4} & \text{if } i + 4 < 8m, \\ -v_{i+4-8m} & \text{if } i + 4 \ge 8m. \end{cases}$$
Then $\Phi^T \Phi = I_{8m}$ and $\Phi^T A_{\tilde{\sigma}^{(8)}_m} \Phi = -A_{\tilde{\sigma}^{(8)}_m}$ for every $m \ge 1$ (proved algebraically in `applyPhi_normSq` and `applyPhi_quad_form` in [`lean/Disproof.lean`](lean/Disproof.lean)). In particular, the spectrum of $A_{\tilde{\sigma}^{(8)}_m}$ is symmetric about $0$, and any upper bound $v^T A_{\tilde{\sigma}^{(8)}_m} v < c\|v\|^2$ for all $v \ne 0$ immediately yields the two-sided bound $|v^T A_{\tilde{\sigma}^{(8)}_m} v| < c\|v\|^2$.

---

## 4. Proof 1: Direct Bloch Decomposition (All $m \ge 1$)

Partition $\mathbb{Z}_{8m}$ into $m$ consecutive cells of $8$ vertices. In block form,
$$A_{\tilde{\sigma}^{(8)}_m} = I_m \otimes B_0 + S_- \otimes B_1 + S_-^T \otimes B_1^T,$$
where $B_0, B_1 \in \mathbb{Z}^{8 \times 8}$ are the exact intra-cell and inter-cell blocks from the proof of Theorem 26 (the only nonzero entries of $B_1$ are $(6,0) \mapsto +1$, $(7,0) \mapsto +1$, $(7,1) \mapsto -1$), and $S_- \in O(m)$ is the **negacyclic shift matrix**:
$$(S_-)_{b, b+1} = 1 \quad (0 \le b \le m - 2), \qquad (S_-)_{m-1, 0} = -1.$$

### Exact Diagonalization of $S_-$

For each $k \in \{0, 1, \dots, m - 1\}$, let $z_k = e^{i(2k+1)\pi/m}$ (so $z_k^m = -1$) and define the explicit geometric-progression vector
$$u_k = \frac{1}{\sqrt{m}}\bigl(1,\; z_k,\; z_k^2,\; \dots,\; z_k^{m-1}\bigr)^T \in \mathbb{C}^m.$$
Directly, $(S_- u_k)_b = m^{-1/2} z_k^{b+1} = z_k (u_k)_b$ for $0 \le b \le m - 2$, and $(S_- u_k)_{m-1} = -m^{-1/2} = m^{-1/2} z_k^m = z_k (u_k)_{m-1}$. Since the $m$ values $z_0, \dots, z_{m-1}$ are pairwise distinct, the vectors $\{u_0, \dots, u_{m-1}\}$ form an orthonormal eigenbasis of the unitary matrix $S_-$ with every $z_k$ occurring with multiplicity $1$.

Conjugating $A_{\tilde{\sigma}^{(8)}_m}$ by $U \otimes I_8$ (where $U = [u_0 \cdots u_{m-1}]$) block-diagonalizes $A_{\tilde{\sigma}^{(8)}_m}$ into the $m$ Hermitian $8 \times 8$ Bloch blocks $H(z_k) = B_0 + z_k B_1 + z_k^{-1} B_1^T$ ($k = 0, \dots, m - 1$). Setting $s_k = z_k + z_k^{-1} = 2\cos\frac{(2k+1)\pi}{m} \in [-2, 2)$, the characteristic polynomial of $H(z_k)$ (Theorem 26, eq. (16)) is
$$P(x, s_k) = x^8 - 16x^6 + 80x^4 - 128x^2 + 38 + s_k(-2x^4 + 16x^2 - 13) + s_k^2.$$

### Strict Upper Bound $\rho(A_{\tilde{\sigma}^{(8)}_m}) < r_*$ and Exact Identification of $\rho$

Let $x_0 = \frac{68}{25} = 2.72$, so $x_0^2 = \frac{4624}{625} = 7.3984$. For every $x \ge x_0$ and every $s \in [-2, 2]$:
$$\frac{\partial P}{\partial s}(x, s) = 2s - 2x^4 + 16x^2 - 13 \le 4 - 2x^4 + 16x^2 - 13 = -2(x^2 - 4)^2 + 23 \le -2\Bigl(\frac{2124}{625}\Bigr)^2 + 23 = -\frac{38377}{390625} < 0.$$
Hence $P(x, s)$ is strictly decreasing in $s$ on $[-2, 2]$ for every $x \ge x_0$ (and in particular for every $x \ge r_* > 2.79 > x_0$).

1. **Strict bound $< r_*$:** At $s = 2$, $P(x, 2) = f(x)\bigl(f(x) + 4x(x^2 - 6)\bigr) \ge 0$ for all $x \ge r_*$ (since $f(x) \ge f(r_*) = 0$ and $4x(x^2 - 6) > 0$ on $[r_*, \infty)$). Because every $m$-th root of $-1$ satisfies $s_k = 2\cos\frac{(2k+1)\pi}{m} \le 2\cos(\pi/m) < 2$, strict decrease in $s$ gives
   $$P(x, s_k) > P(x, 2) \ge 0 \qquad \text{for all } x \ge r_* \text{ and all } k \in \{0, \dots, m - 1\}.$$
   Since $P(x, s_k)$ is even in $x$ and all eigenvalues of the real symmetric matrix $A_{\tilde{\sigma}^{(8)}_m}$ are real, every eigenvalue $\lambda$ satisfies $|\lambda| < r_*$.
2. **Exact identification of $\rho(A_{\tilde{\sigma}^{(8)}_m})$ via $s_{\max} = 2\cos(\pi/m)$:** Direct rational evaluation gives
   $$P\Bigl(\frac{68}{25},\; -2\Bigr) = -\frac{184{,}210{,}024{,}124}{152{,}587{,}890{,}625} \approx -1.2072 < 0.$$
   Since $\partial_s P(x_0, s) < 0$ on $[-2, 2]$, we have $P(x_0, s) \le P(x_0, -2) < 0$ for every $s \in [-2, 2]$. By monicity in $x$ ($\lim_{x \to +\infty} P(x, s) = +\infty$), the largest real root $r(s)$ of $P(\cdot, s)$ satisfies $r(s) > x_0$ for every $s \in [-2, 2]$. Consequently, whenever $-2 \le s_1 < s_2 \le 2$, evaluating at $x = r(s_1) > x_0$ gives $P(r(s_1), s_2) < P(r(s_1), s_1) = 0$, so by monicity $P(\cdot, s_2)$ has a root strictly larger than $r(s_1)$, i.e., $r(s_1) < r(s_2)$. By evenness of $P(\cdot, s_k)$ (or equivalently the anti-symmetry $\Phi^T A \Phi = -A$), the spectral radius of block $H(z_k)$ is $r(s_k)$. Hence the overall spectral radius is attained at $s_{\max} = \max_k s_k = 2\cos(\pi/m)$:
   $$\rho\bigl(A_{\tilde{\sigma}^{(8)}_m}\bigr) = r\bigl(2\cos(\pi/m)\bigr) < r(2) = r_* \qquad \text{for every } m \ge 1.$$

### Asymptotic Gap of the Twisted Family $\tilde{\sigma}^{(8)}_m$

At $(x, s) = (r_*, 2)$, writing $P(x, 2) = f(x)g(x)$ with $g(x) = f(x) + 4x(x^2 - 6)$ gives
$$P_x(r_*, 2) = f'(r_*)g(r_*) > 0 \quad (\approx 380.221), \qquad P_s(r_*, 2) < 0 \quad (\approx -5.944).$$
By the implicit function theorem, $s \mapsto r(s)$ is smooth near $s = 2$ with derivative $r'(2) = -P_s(r_*, 2) / P_x(r_*, 2) > 0$. Since $2 - 2\cos(\pi/m) = \pi^2/m^2 + O(m^{-4})$, the twisted family satisfies
$$r_* - \rho\bigl(A_{\tilde{\sigma}^{(8)}_m}\bigr) = \frac{-P_s(r_*, 2)}{P_x(r_*, 2)}\,\frac{\pi^2}{m^2} + O(m^{-4}) \approx \frac{0.15430}{m^2}.$$
*(This $\Theta(m^{-2})$ asymptotic describes the specific twisted family $\tilde{\sigma}^{(8)}_m$, not necessarily the global minimum $\min_\sigma \rho(A_\sigma)$.)*

---

## 5. Proof 2: Exact Pure-Algebraic $10 \times 10$ KYP Sum-of-Squares Certificate (Formalized in Lean 4 for All $m \ge 1$)

To obtain a **100% elementary, Mathlib-free, trigonometry-free, complex-number-free** Lean 4 proof valid simultaneously for every $m \ge 1$ over any nontrivial linearly ordered commutative ring $K$ (`OrdCommRing K`, which need not admit division by $5$ or any other integer) containing a root $r_*$ of $f$ with $2 r_* \ge 5$, we work directly with a scaled pure-integer Kalman–Yakubovich–Popov (KYP) certificate in the formal quotient ring $\mathbb{Z}[X]/(f(X))$, and then apply the evaluation ring homomorphism $\mathrm{eval}_{r_*} \colon \mathbb{Z}[X]/(f(X)) \to K$ sending $X \mapsto r_*$ (`evalZr` in `lean/Disproof.lean`).

### Scaled Pure-Integer Interface Splitting and Block Telescoping

Define the symmetric $2 \times 2$ interface matrix $Q_5 \in (\mathbb{Z}[X]/(f(X)))^{2 \times 2}$ by
$$Q_5(X) = \begin{pmatrix} -3X^3 + 2X^2 + 24X - 9 & -5 \\ -5 & -10X^3 + 15X^2 + 70X - 90 \end{pmatrix},$$
and form the $10 \times 10$ symmetric matrix $W_5(X) \in (\mathbb{Z}[X]/(f(X)))^{10 \times 10}$:
$$W_5(X) = \begin{pmatrix} 5(X I_8 - B_0) - \iota_{01}(Q_5(X)) & -5 B_{1,\{0,1\}} \\ -5 B_{1,\{0,1\}}^T & Q_5(X) \end{pmatrix},$$
where $\iota_{01}(Q_5)$ embeds $Q_5$ in coordinates $\{0,1\}$ and $B_{1,\{0,1\}} \in \mathbb{Z}^{8 \times 2}$ contains the two nonzero columns of $B_1$. (Over $\mathbb{Q}[r_*]$, $W_5(r_*) = 5W$ where $Q = \frac{1}{5}Q_5(r_*)$ has off-diagonal entry $-1$; working with $W_5$ and $Q_5$ avoids any division by $5$.)

For any $m \ge 1$ and any vector $v \in K^{8m}$, define the $m$ local $10$-vectors $y^{(b)} \in K^{10}$ ($b = 0, \dots, m - 1$) by
$$y^{(b)}_j = v_{8b+j} \quad (0 \le j \le 7), \qquad y^{(b)}_{8+t} = \begin{cases} v_{8(b+1)+t} & (b + 1 < m), \\ -v_t & (b = m - 1) \end{cases} \quad (t \in \{0, 1\}).$$
Because $\mathrm{eval}_{r_*}(Q_5)$ is a homogeneous quadratic form, $(-v_0, -v_1)\,\mathrm{eval}_{r_*}(Q_5)\,(-v_0, -v_1)^T = (v_0, v_1)\,\mathrm{eval}_{r_*}(Q_5)\,(v_0, v_1)^T$, so the $Q_5$-terms telescope cyclically to zero and yield the exact scaled identity over any `OrdCommRing K` (`kyp_telescope`):
$$5\Bigl(r_* \|v\|^2 - v^T A_{\tilde{\sigma}^{(8)}_m} v\Bigr) = \sum_{b=0}^{m-1} (y^{(b)})^T\,\mathrm{eval}_{r_*}(W_5)\,y^{(b)}.$$

### Pure-Integer $LDL^T$ Identity in $\mathbb{Z}[X]/(f(X))$

Multiplying by the positive integer $M_5 = 262{,}088{,}497{,}495{,}123{,}440$ (so $5 M_5 = M = 1{,}310{,}442{,}487{,}475{,}617{,}200$), the $10 \times 10$ matrix $W_5(X)$ satisfies the exact rank-$9$ identity in the formal quotient ring $\mathbb{Z}[X]/(f(X))$ (verified entry-by-entry by kernel `decide` in `kyp_ldlt_exact`):
$$M_5 \cdot W_5(X) = \sum_{k=0}^{8} \mu_k \cdot P_k(X) \cdot u_k(X)\, u_k(X)^T,$$
where:
1. Each $\mu_k \in \mathbb{Z}_{>0}$ is a positive integer;
2. Each $P_k(X) \in \mathbb{Z}[X]/(f(X))$ evaluates to a strictly positive element $\mathrm{eval}_{r_*}(P_k) > 0$ in $K$, certified via pure-integer interval arithmetic on the exact root bracket $27936 < 10000\,r_* < 27937$ (`fPoly_root_bracket` + `evalZr_pos_of_intervalLB` + `kyp_p_interval_pos`);
3. Each $u_k(X) \in (\mathbb{Z}[X]/(f(X)))^{10}$ is upper triangular ($u_k[i] = 0$ for $i < k$) with positive integer diagonal entry $u_k[k] = s_k > 0$ ($s = (1, 4, 1, 15, 20, 205, 1121, 2876, 1)$) and at most $3$ nonzero entries;
4. Every $u_k(X)$ annihilates the formal kernel vector $y^{\mathrm{ker}}(X) \in (\mathbb{Z}[X]/(f(X)))^{10}$ in $\mathbb{Z}[X]/(f(X))$ (`kyp_ker_null`), normalized with $y^{\mathrm{ker}}_1 = y^{\mathrm{ker}}_9 = 1$.

### Strict Positivity from the Anti-Periodic Twist & Formalization Scope

Evaluating via $\mathrm{eval}_{r_*}$ shows $M_5 \cdot 5\,(r_*\|v\|^2 - v^T A_{\tilde{\sigma}^{(8)}_m} v) \ge 0$. If equality holds, then $\mathrm{eval}_{r_*}(u_k)^T y^{(b)} = 0$ for every $b \in \{0, \dots, m - 1\}$ and every $k \in \{0, \dots, 8\}$. By downward back-substitution (`kyp_ker_characterization`),
$$y^{(b)}_j = \mathrm{eval}_{r_*}(y^{\mathrm{ker}}_j) \cdot y^{(b)}_9 \qquad \forall b, j,$$
and in particular $y^{(b)}_1 = y^{(b)}_9$ for all $b$. This forces
$$v_1 = v_9 = v_{17} = \dots = v_{8(m-1)+1} = -v_1 \implies 2 v_1 = 0 \implies v_1 = 0.$$
Hence $y^{(b)}_9 = 0$ for every $b$, so $y^{(b)}_j = 0$ for all $b, j$, i.e., $v = 0$.

Combined with the anti-symmetry $\Phi$ (`applyPhi_quad_form`) and the symmetry lemma `symm_complex_eigenvalue_is_real`, this proves **Main Theorem 1 (`disproof_conjecture_28_all_m`)**: over any `OrdCommRing K` containing a root $r$ of $f$ with $5 \le 2r$, for every $m \ge 1$ and every nonzero paired vector $(u, w) \in K^{8m} \times K^{8m}$ satisfying $A u = \alpha u - \beta w$ and $A w = \beta u + \alpha w$, we have $\beta = 0$ and $-r < \alpha < r$.

**Formalization boundary:** `lean/Disproof.lean` is completely self-contained (zero Mathlib) and proves this statement abstractly over any `OrdCommRing K` without constructing $\mathbb{R}$ or defining $\rho(A)$ inside Lean. Instantiating `K = ℝ` (which satisfies the `OrdCommRing` axioms and, by IVT on $f(27936/10000) < 0 < f(27937/10000)$ plus strict monotonicity on $[5/2, \infty)$, contains the unique largest real root $r_* > 5/2$) and noting that $\rho(A)$ is the maximum modulus of the complex eigenvalues of the finite real symmetric matrix $A_{\tilde{\sigma}^{(8)}_m}$ uses standard finite-dimensional spectral theory.

---

## 6. Proof 3: Concrete $m = 4$ ($n = 32$) Pure-Integer Gram-Plus-Residual Certificate

At $m = 4$ ($n = 32$), we additionally provide an explicit rational separation with $q = \frac{279}{100} = 2.79$:

1. **Exact polynomial bracket (`fPoly_root_bracket`, `fPoly_root_gt_279_100`):** Direct exact evaluations give
   $$f\Bigl(\frac{279}{100}\Bigr) = -\frac{6{,}766{,}519}{10^8} < 0, \qquad f\Bigl(\frac{27936}{10000}\Bigr) = -\frac{12{,}930{,}244}{152{,}587{,}890{,}625} < 0, \qquad f\Bigl(\frac{27937}{10000}\Bigr) = \frac{18{,}013{,}867{,}428{,}961}{10^{16}} > 0.$$
   Since $f$ is strictly increasing on $[\frac{5}{2}, \infty)$ (`fPoly_strictMono`), the unique root $r_* \ge \frac{5}{2}$ satisfies
   $$\frac{279}{100} < \frac{27936}{10000} < r_* < \frac{27937}{10000}.$$
2. **Sparse integer Gram factor + strictly diagonally dominant residual (`disproof_n32_rational`):** Using a sparse integer matrix $C_{32} \in \mathbb{Z}^{32 \times 32}$ ($149$ nonzero entries, at most $5$ nonzeros per column, max entry $6677$, obtained by rounding a shifted Cholesky factor at scale $4000$), define the exact integer residual
   $$R_{32} := 44{,}640{,}000\,I_{32} - 16{,}000{,}000\,A_{\tilde{\sigma}^{(8)}_4} - C_{32} C_{32}^T.$$
   Note that $C_{32} C_{32}^T$ is an integer Gram matrix (not an exact Cholesky factorization of the shifted matrix); strict positive-definiteness comes from verifying by kernel `decide` that $R_{32}$ is symmetric and strictly diagonally dominant in every row (`R32_symm`, `R32_strict_diag_dom`), with minimum row margin $3443 > 0$. Thus $16{,}000{,}000\,(\frac{279}{100} I_{32} - A_{\tilde{\sigma}^{(8)}_4}) = C_{32} C_{32}^T + R_{32} \succ 0$, and anti-symmetry $\Phi$ gives $\frac{279}{100} I_{32} + A_{\tilde{\sigma}^{(8)}_4} \succ 0$.
3. **Exact rational $LDL^T$ (`scripts/verify.py`):** Independently factors both $\frac{279}{100}I_{32} - A_{\tilde{\sigma}^{(8)}_4}$ ($\min D_i \approx 0.175016$) and $\frac{279}{100}I_{32} + A_{\tilde{\sigma}^{(8)}_4}$ ($\min D_i \approx 0.051412$) exactly over $\mathbb{Q}$.

---

## 7. Numerical Table and Structural Context

Selected values from `scripts/verify.py` (which checks exact entrywise signing validity and $\rho(A_{\tilde{\sigma}^{(8)}_m}) < r_*$ for every $m = 1, 2, \dots, 32$ and exact orthogonal anti-symmetry $\Phi$ for every $m = 1, 2, \dots, 12$):

| $m$ | $n = 8m$ | $\rho(A_{\sigma^{(8)}_m})$ ($\alpha = +1$) | $\rho(A_{\tilde{\sigma}^{(8)}_m})$ (Twisted, $\alpha = -1$) | Gap $r_* - \rho(A_{\tilde{\sigma}^{(8)}_m})$ | $\rho_-(n)$ (Prop 25) |
|---:|---:|---:|---:|---:|---:|
| 1 | 8 | $2.793604493335$ | $2.722905353179$ | $7.070 \times 10^{-2}$ | $2.326846269605$ |
| 2 | 16 | $2.793604493335$ | $2.760300121834$ | $3.330 \times 10^{-2}$ | $2.694804747546$ |
| 3 | 24 | $2.793604493335$ | $2.777458194775$ | $1.615 \times 10^{-2}$ | $2.768375418932$ |
| **4** | **32** | **$2.793604493335$** | **$2.784269799308$** | **$9.335 \times 10^{-3}$** | **$2.794517780553$** |
| **5** | **40** | **$2.793604493335$** | **$2.787557630640$** | **$6.047 \times 10^{-3}$** | **$2.806686607689$** |
| **6** | **48** | **$2.793604493335$** | **$2.789378330264$** | **$4.226 \times 10^{-3}$** | **$2.813315015302$** |
| **7** | **56** | **$2.793604493335$** | **$2.790487740623$** | **$3.117 \times 10^{-3}$** | **$2.817317916769$** |
| **8** | **64** | **$2.793604493335$** | **$2.791212397496$** | **$2.392 \times 10^{-3}$** | **$2.819918441046$** |
| 10 | 80 | $2.793604493335$ | $2.792069189132$ | $1.535 \times 10^{-3}$ | $2.822979161924$ |
| 12 | 96 | $2.793604493335$ | $2.792536672633$ | $1.068 \times 10^{-3}$ | $2.824642910037$ |
| 16 | 128 | $2.793604493335$ | $2.793002931923$ | $6.016 \times 10^{-4}$ | $2.826297996630$ |
| 32 | 256 | $2.793604493335$ | $2.793453883886$ | $1.506 \times 10^{-4}$ | $2.827894720424$ |

### Why Remark 27 Missed This Family & Corrected Open Question

In Remark 27 (§12.2) of `arXiv:2607.17343v2`, the author exhaustively scanned period-$p$ ($p \in \{2,4,8,16\}$) step-$2$ patterns with every step-$1$ edge fixed to $+1$, which restricts to Hamilton-cycle holonomy $\alpha = +1$ (as the author explicitly noted). Because the spectral maximum of the Bloch family $H(z)$ is attained at $z = 1$ ($s = 2$), switching to the opposite Hamilton-cycle holonomy $\alpha = -1$ replaces $z^m = +1$ by $z^m = -1$, eliminating the peak momentum $z = 1$ and strictly lowering the spectral radius of the twisted family below $r_*$ by $\Theta(m^{-2})$ for every $m \ge 1$.

While Conjecture 28 fails at every finite $m \ge 4$, the natural **asymptotic** question $\lim_{m \to \infty} \min_\sigma \rho(A_\sigma) \stackrel{?}{=} r_*$ — as well as whether $\tilde{\sigma}^{(8)}_m$ itself attains the global minimum on $C_{8m}(1,2)$ for $m \ge 4$ — remains open.
