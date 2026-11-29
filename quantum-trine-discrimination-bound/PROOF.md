# Proof of Conjecture 6.3 (The Trine Bound)

**Target:** Mihály Weiner, *"Classical, quantum, and general probabilistic state-discrimination profiles"*, [`arXiv:2609.17920v1`](https://arxiv.org/abs/2609.17920v1) (September 15, 2026), Conjecture 6.3.

**Result:** **PROVED** in full generality for all mixed quantum state triples in arbitrary finite Hilbert-space dimension $\mathbb{C}^d$ (and, more generally, for triples of normal states on any von Neumann algebra where spectral sign involutions lie in the algebra), together with a sharp homogeneous prior-weighted bound.

**Verification Architecture:** This proof combines:
1. A **Lean 4 machine-checked universal algebraic NC-SOS theorem** (`lean/TrineBound/`, zero Mathlib, zero `sorry`, zero `native_decide`), proving the exact degree-$4$ non-commutative sum-of-squares POVM identities, positivity, and linear-functional inequalities for any unital associative real $*$-algebra equipped with supplied self-adjoint involutions $(a, b, c)$ and positive linear functionals $(\psi_1, \psi_2, \psi_3)$; and
2. A **handwritten finite-dimensional quantum-information reduction** (Section 2 below), specializing the real $*$-algebra to $M_d(\mathbb{C})$ with pairwise Helstrom spectral sign involutions and state functionals $\psi_i(X) = \operatorname{Re}\operatorname{Tr}(w_i \rho_i X)$ to deduce Conjecture 6.3 and Corollary 3.

---

## 1. Statement of the Results

For density matrices $\rho_1, \rho_2, \rho_3 \in \mathcal{D}_d = \{\rho \in M_d(\mathbb{C}) : \rho \ge 0,\ \operatorname{Tr}\rho = 1\}$ on an arbitrary finite-dimensional complex Hilbert space $\mathbb{C}^d$, recall the unnormalized minimum-error discrimination profile from Section 2 and Section 6.1 of Weiner (2026):
$$
\mathsf{S}_H := \max_{\substack{M_i \ge 0\ (i \in H) \\ \sum_{i \in H} M_i = \mathbb{I}}} \sum_{i \in H} \operatorname{Tr}(\rho_i M_i),
\qquad
F(H) := |H| - \mathsf{S}_H.
$$
For pairs, the Helstrom formula gives $F(ij) = 1 - \delta_{ij}$ with $\delta_{ij} := \frac{1}{2}\|\rho_i - \rho_j\|_1$. Setting $\mathsf{S} := \mathsf{S}_{123}$ and $T := \delta_{12} + \delta_{13} + \delta_{23}$, the nonclassicality functional $\beta$ is
$$
\beta(\rho_1, \rho_2, \rho_3) := F(123) - F(12) - F(13) - F(23) = T - \mathsf{S}.
$$

### Theorem 1 (Resolution of Conjecture 6.3 — The Trine Bound)
*For every finite dimension $d \ge 1$ and every triple of quantum density matrices $(\rho_1, \rho_2, \rho_3) \in \mathcal{D}_d^3$,*
$$
\beta(\rho_1, \rho_2, \rho_3) \;\le\; \beta_{\mathrm{tr}} := \frac{3\sqrt{3}}{2} - 2 \;\approx\; 0.598076211353316.
$$
*Hence the dimension-unrestricted quantum supremum is exactly $\beta_{\mathrm{Q}} = \frac{3\sqrt{3}}{2} - 2$, attained by the qubit trine.*

The algebraic core of the proof is a universal degree-$4$ non-commutative sum-of-squares (NC-SOS) operator theorem.

### Theorem 2 (Universal Explicit POVM for Three Self-Adjoint Involutions — Lean-Verified)
*Let $\mathcal{A}$ be any unital associative $*$-algebra over an ordered real field $R$ containing $\sqrt{3}$ (in particular $R = \mathbb{R}$, with $\mathcal{A} = M_d(\mathbb{C})$ viewed as a real $*$-algebra, or any unital $C^*$-algebra), and let $a, b, c \in \mathcal{A}$ be any three supplied self-adjoint involutions:*
$$
a^* = a,\quad b^* = b,\quad c^* = c, \qquad a^2 = b^2 = c^2 = \mathbb{I}.
$$
*Let $\lambda := \sqrt{3} - \frac{4}{3}$. There exists an explicit degree-$4$ $*$-polynomial $M_1(a, b, c) \in \frac{1}{1296}\mathbb{Z}[\sqrt{3}][\mathbb{Z}_2 * \mathbb{Z}_2 * \mathbb{Z}_2]$ such that, defining*
$$
M_2 := M_1(c, -a, -b), \qquad M_3 := M_1(-b, -c, a),
$$
*the triple $(M_1, M_2, M_3)$ satisfies the following three universal algebraic identities:*
1. *(Exact partition of unity)* $M_1 + M_2 + M_3 = \mathbb{I}$.
2. *(Exact Hermitian sum of squares — positivity)* $M_1$, $M_2$, and $M_3$ are positive $\mathbb{Q}(\sqrt{3})$-linear combinations of elements of the form $X^* X$; hence $\varphi(M_i) \ge 0$ for every positive $R$-linear functional $\varphi : \mathcal{A} \to R$ ($\varphi(X^* X) \ge 0$).
3. *(Exact margin sum of squares)* The three remainders
   $$
   S_1 := M_1 - \frac{1}{2}(a + b - \lambda \mathbb{I}), \qquad
   S_2 := M_2 - \frac{1}{2}(-a + c - \lambda \mathbb{I}), \qquad
   S_3 := M_3 - \frac{1}{2}(-b - c - \lambda \mathbb{I})
   $$
   are positive $\mathbb{Q}(\sqrt{3})$-linear combinations of elements of the form $Y^* Y$; hence for every positive $R$-linear functional $\varphi : \mathcal{A} \to R$,
   $$
   \varphi(M_1) \ge \frac{1}{2}\varphi(a + b) - \frac{\lambda}{2}\varphi(\mathbb{I}), \qquad
   \varphi(M_2) \ge \frac{1}{2}\varphi(-a + c) - \frac{\lambda}{2}\varphi(\mathbb{I}), \qquad
   \varphi(M_3) \ge \frac{1}{2}\varphi(-b - c) - \frac{\lambda}{2}\varphi(\mathbb{I}).
   $$

### Corollary 3 (Homogeneous Prior-Weighted Trine Bound)
*For every finite dimension $d \ge 1$, every triple of density matrices $(\rho_1, \rho_2, \rho_3) \in \mathcal{D}_d^3$, and every triple of nonnegative weights $w = (w_1, w_2, w_3) \in \mathbb{R}_+^3$, recall the homogeneous prior-weighted error $E_\rho(w) := \sum_{i=1}^3 w_i - \max_{\{M_i\}} \sum_{i=1}^3 w_i \operatorname{Tr}(\rho_i M_i)$ (Weiner 2026, Eq. (62)) and witness $B_w := E_\rho(w) - E_\rho(w_{12}) - E_\rho(w_{13}) - E_\rho(w_{23})$ (Weiner 2026, Eq. (63), where $w_{ij}$ sets the omitted coordinate to $0$). Then*
$$
B_w \;\le\; \left(\frac{\sqrt{3}}{2} - \frac{2}{3}\right)(w_1 + w_2 + w_3) \;=\; \frac{\beta_{\mathrm{tr}}}{3}(w_1 + w_2 + w_3).
$$
*The coefficient $\frac{\beta_{\mathrm{tr}}}{3} = \frac{\sqrt{3}}{2} - \frac{2}{3}$ is sharp as a single homogeneous constant valid over all priors $w \in \mathbb{R}_+^3$ (attained at equal priors $w = (1, 1, 1)$ by the qubit trine; we do not assert sharpness at each fixed unequal prior $w$). Setting $w = (1, 1, 1)$ recovers Theorem 1 immediately.*

> **Remark on scope beyond finite dimensions (von Neumann algebras vs. general $C^*$-algebras).**
> Theorem 2 holds in any unital real $*$-algebra — including any unital $C^*$-algebra — **provided** self-adjoint involutions $a, b, c$ are supplied inside the algebra. To deduce a state-discrimination bound directly via in-algebra Helstrom sign involutions, the algebra must contain the spectral projections of differences of positive functionals; this holds automatically for $M_d(\mathbb{C})$ and, more generally, for any **von Neumann algebra** ($W^*$-algebra, such as $\mathcal{B}(\mathcal{H})$) with normal states. In a general unital $C^*$-algebra, optimal Helstrom sign involutions need not belong to the algebra itself: for instance, in $C([-1, 1])$, the states with densities $(1+x)/2$ and $(1-x)/2$ have difference of total-variation norm $1$, whereas the only self-adjoint involutions in $C([-1,1])$ are the constant functions $\pm 1$, which pair to $0$ with their difference. Thus, for general $C^*$-algebras, an in-algebra Helstrom reduction requires passing to the enveloping von Neumann algebra $\mathcal{A}^{**}$ (where spectral sign involutions exist) or restricting to algebras containing the Helstrom involutions.

---

## 2. Handwritten Finite-Dimensional Quantum-Information Reduction

This section proves Corollary 3 (and hence Theorem 1) from Theorem 2. (The algebraic Theorem 2 is formally verified in Lean 4; the finite-dimensional matrix specialization in this section is handwritten.)

Let $d \ge 1$, let $\rho_1, \rho_2, \rho_3 \in \mathcal{D}_d$, and let $w = (w_1, w_2, w_3) \in \mathbb{R}_+^3$. Write $A_i := w_i \rho_i \in M_d(\mathbb{C})$, so $A_i \ge 0$ and $\operatorname{Tr}(A_i) = w_i \ge 0$ (including the degenerate case $w_i = 0$, where $A_i = 0$).

### Step 1: Real $*$-algebra structure and positive linear functionals
View $\mathcal{A} := M_d(\mathbb{C})$ as a unital associative $*$-algebra over the ordered real field $R = \mathbb{R}$ (with real scalar multiplication, matrix multiplication, and conjugate transpose $X^* = X^\dagger$). For any positive semidefinite matrix $P \in M_d(\mathbb{C})$ ($P \ge 0$), define the $\mathbb{R}$-linear functional
$$
\varphi_P(X) := \operatorname{Re}\operatorname{Tr}(P X).
$$
Then $\varphi_P$ is positive on $\mathcal{A}$: for every $X \in M_d(\mathbb{C})$,
$$
\varphi_P(X^* X) = \operatorname{Re}\operatorname{Tr}(P X^\dagger X) = \operatorname{Tr}\bigl((X P^{1/2})^\dagger (X P^{1/2})\bigr) = \|X P^{1/2}\|_2^2 \ge 0,
$$
and $\varphi_P(\mathbb{I}) = \operatorname{Tr}(P) \ge 0$ (consistent with $\varphi_P(\mathbb{I}) = \varphi_P(\mathbb{I}^* \mathbb{I}) \ge 0$). In particular, set $\psi_i := \varphi_{A_i}$ for $i = 1, 2, 3$, so $\psi_i(\mathbb{I}) = w_i$, and for every vector $v \in \mathbb{C}^d$ consider the rank-one positive functional $\varphi_{|v\rangle\langle v|}(X) = \operatorname{Re}\langle v, X v \rangle$.

### Step 2: Weighted Helstrom representation and spectral sign involutions
For each pair $1 \le i < j \le 3$, the binary weighted success is
$$
\mathsf{S}_\rho(w_{ij}) = \max_{0 \le P \le \mathbb{I}} \bigl(\operatorname{Tr}(A_i P) + \operatorname{Tr}(A_j(\mathbb{I} - P))\bigr) = \frac{w_i + w_j + \|A_i - A_j\|_1}{2},
$$
so $E_\rho(w_{ij}) = (w_i + w_j) - \mathsf{S}_\rho(w_{ij}) = \frac{1}{2}(w_i + w_j - \|A_i - A_j\|_1)$. Summing over the three pairs gives
$$
E_\rho(w_{12}) + E_\rho(w_{13}) + E_\rho(w_{23}) = (w_1 + w_2 + w_3) - \frac{1}{2}\sum_{1 \le i < j \le 3}\|A_i - A_j\|_1.
$$
Since $E_\rho(w) = (w_1 + w_2 + w_3) - \mathsf{S}_\rho(w)$, we obtain the exact identity
$$
B_w = \frac{1}{2}\Bigl(\|A_1 - A_2\|_1 + \|A_1 - A_3\|_1 + \|A_2 - A_3\|_1\Bigr) - \mathsf{S}_\rho(w).
$$

For any Hermitian matrix $D \in M_d(\mathbb{C})$, choose an orthonormal eigenbasis $D = \sum_{k=1}^d \lambda_k |v_k\rangle\langle v_k|$ ($\lambda_k \in \mathbb{R}$) and define the spectral sign involution (assigning $+1$ on the kernel $\lambda_k = 0$):
$$
W(D) := \sum_{k : \lambda_k \ge 0} |v_k\rangle\langle v_k| - \sum_{k : \lambda_k < 0} |v_k\rangle\langle v_k|.
$$
Then $W(D)^* = W(D)$, $W(D)^2 = \mathbb{I}$, and $\operatorname{Re}\operatorname{Tr}(W(D) D) = \operatorname{Tr}(W(D) D) = \sum_{k=1}^d |\lambda_k| = \|D\|_1$.

Set
$$
a := W(A_1 - A_2), \qquad b := W(A_1 - A_3), \qquad c := W(A_2 - A_3).
$$
Then $(a, b, c)$ is a triple of self-adjoint involutions in $M_d(\mathbb{C})$, and
$$
\begin{aligned}
\frac{1}{2}\sum_{1 \le i < j \le 3}\|A_i - A_j\|_1
&= \frac{1}{2}\Bigl(\bigl(\psi_1(a) - \psi_2(a)\bigr) + \bigl(\psi_1(b) - \psi_3(b)\bigr) + \bigl(\psi_2(c) - \psi_3(c)\bigr)\Bigr) \\
&= \frac{1}{2}\Bigl(\psi_1(a + b) + \psi_2(-a + c) + \psi_3(-b - c)\Bigr).
\end{aligned}
$$

### Step 3: Applying Theorem 2 to obtain a feasible POVM and the bound
Apply Theorem 2 to $(a, b, c)$ in $M_d(\mathbb{C})$, yielding explicit matrices $M_1, M_2, M_3 \in M_d(\mathbb{C})$.
- **Self-adjointness and matrix positivity:** By part (2) of Theorem 2, each $M_i$ is a positive $\mathbb{Q}(\sqrt{3})$-linear combination of terms $X^* X$ in $M_d(\mathbb{C})$, so each $M_i$ is Hermitian ($M_i^\dagger = M_i$). Furthermore, applying the rank-one positive functional $\varphi_{|v\rangle\langle v|}$ gives $\langle v, M_i v \rangle = \operatorname{Re}\langle v, M_i v \rangle = \varphi_{|v\rangle\langle v|}(M_i) \ge 0$ for every $v \in \mathbb{C}^d$, hence $M_i \ge 0$ in the Loewner order.
- **POVM feasibility:** Together with part (1) of Theorem 2 ($M_1 + M_2 + M_3 = \mathbb{I}$), $(M_1, M_2, M_3)$ is a valid three-outcome POVM on $\mathbb{C}^d$. Consequently, the optimal weighted discrimination score satisfies
  $$
  \mathsf{S}_\rho(w) \;\ge\; \sum_{i=1}^3 \operatorname{Tr}(A_i M_i) = \psi_1(M_1) + \psi_2(M_2) + \psi_3(M_3).
  $$
- **Bounding $B_w$ and $\beta$:** Summing the three inequalities of part (3) of Theorem 2 for $\psi_1, \psi_2, \psi_3$ gives (this exact combined inequality is `TrineBound.prior_weighted_trine_bound` in Lean):
  $$
  \frac{1}{2}\Bigl(\bigl(\psi_1(a) - \psi_2(a)\bigr) + \bigl(\psi_1(b) - \psi_3(b)\bigr) + \bigl(\psi_2(c) - \psi_3(c)\bigr)\Bigr)
  - \bigl(\psi_1(M_1) + \psi_2(M_2) + \psi_3(M_3)\bigr)
  \;\le\; \left(\frac{\sqrt{3}}{2} - \frac{2}{3}\right)(w_1 + w_2 + w_3).
  $$
  Because $\mathsf{S}_\rho(w) \ge \psi_1(M_1) + \psi_2(M_2) + \psi_3(M_3)$, substituting into $B_w$ immediately gives Corollary 3:
  $$
  B_w \;\le\; \left(\frac{\sqrt{3}}{2} - \frac{2}{3}\right)(w_1 + w_2 + w_3).
  $$
  Setting $w = (1, 1, 1)$ gives $\beta(\rho_1, \rho_2, \rho_3) = B_{(1,1,1)} \le \frac{3\sqrt{3}}{2} - 2 = \beta_{\mathrm{tr}}$ (the corresponding equal-weight functional inequality is `TrineBound.conjecture_6_3_trine_bound` in Lean). Since the qubit trine achieves $\beta = \frac{3\sqrt{3}}{2} - 2$, this proves Theorem 1 (Conjecture 6.3). $\square$

---

## 3. Explicit Construction and Exact $\mathbb{Z}[\sqrt{3}]$ / $\mathbb{Q}(\sqrt{3})$ Proof of Theorem 2

Work in the free-product group $*$-algebra over $\mathbb{Q}(\sqrt{3})$ generated by three self-adjoint involutions $a, b, c$ ($a^* = a, b^* = b, c^* = c$, $a^2 = b^2 = c^2 = 1$). Let $\sigma$ be the order-$3$ signed $*$-automorphism defined on generators by
$$
\sigma(a) = c, \qquad \sigma(b) = -a, \qquad \sigma(c) = -b.
$$
Note that $\sigma^3 = \mathrm{id}$, $\sigma(a + b) = -a + c$, and $\sigma^2(a + b) = -b - c$.

### 3.1 Symmetry-adapted trine-kernel basis
At the qubit trine, $a, b, c$ satisfy $a - b + c = 0$, $ab + ba = 1$, $ac + ca = -1$, $bc + cb = 1$, and $u := (a + b)/\sqrt{3}$ has eigenvalues $\pm 1$. Every basis polynomial below is even or odd under the $2 \leftrightarrow 3$ swap $(a, b, c) \mapsto (b, a, -c)$ and vanishes on the corresponding trine kernel eigenspace:

- **Even basis for $M_1$** ($u^{(1,E)} = (u_0^{(1,E)}, u_1^{(1,E)}, u_2^{(1,E)}, u_3^{(1,E)})$):
  $$
  \begin{aligned}
  u_0^{(1,E)} &= \sqrt{3} + a + b, \\
  u_1^{(1,E)} &= 1 - (ab + ba), \\
  u_2^{(1,E)} &= 2 + (ac + ca - bc - cb), \\
  u_3^{(1,E)} &= ac - ca - bc + cb.
  \end{aligned}
  $$
- **Odd basis for $M_1$** ($u^{(1,O)} = (u_0^{(1,O)}, u_1^{(1,O)}, u_2^{(1,O)})$):
  $$
  \begin{aligned}
  u_0^{(1,O)} &= a - b + c, \\
  u_1^{(1,O)} &= \sqrt{3}(a - b) + (ab - ba), \\
  u_2^{(1,O)} &= ac + ca + bc + cb.
  \end{aligned}
  $$
- **Even and odd bases for $S_1 = M_1 - \frac{1}{2}(a + b - \lambda \mathbb{I})$**: identical except flipping the sign of $\sqrt{3}$ in $u_0^{(2,E)}$ and $u_1^{(2,O)}$:
  $$
  u_0^{(2,E)} = -\sqrt{3} + a + b, \qquad u_1^{(2,O)} = -\sqrt{3}(a - b) + (ab - ba),
  $$
  with $u_k^{(2,E)} = u_k^{(1,E)}$ ($k=1,2,3$) and $u_k^{(2,O)} = u_k^{(1,O)}$ ($k=0,2$).

### 3.2 Exact Gram matrices over $\mathbb{Z}[\sqrt{3}]$ (denominator-cleared by $1296 = 6^4$)
Define the four symmetric matrices with entries in $\mathbb{Z}[\sqrt{3}]$:
$$
\widetilde{A}_1 :=
\begin{pmatrix}
84 - 12\sqrt{3} & -90 + 40\sqrt{3} & -27 + 16\sqrt{3} & 63 - 36\sqrt{3} \\
-90 + 40\sqrt{3} & -48 + 36\sqrt{3} & 3 & -6 + 6\sqrt{3} \\
-27 + 16\sqrt{3} & 3 & -24 + 15\sqrt{3} & 48 - 27\sqrt{3} \\
63 - 36\sqrt{3} & -6 + 6\sqrt{3} & 48 - 27\sqrt{3} & -30 + 21\sqrt{3}
\end{pmatrix},
\qquad
\widetilde{B}_1 :=
\begin{pmatrix}
4 - 2\sqrt{3} & 0 & 0 \\
0 & -2 + 2\sqrt{3} & -4 + 2\sqrt{3} \\
0 & -4 + 2\sqrt{3} & 2 - \sqrt{3}
\end{pmatrix},
$$
$$
\widetilde{A}_2 :=
\begin{pmatrix}
-78 + 96\sqrt{3} & -18 + 34\sqrt{3} & -27 + 16\sqrt{3} & -9 + 12\sqrt{3} \\
-18 + 34\sqrt{3} & -30 + 36\sqrt{3} & 3 & -6 + 6\sqrt{3} \\
-27 + 16\sqrt{3} & 3 & 24 - 12\sqrt{3} & 0 \\
-9 + 12\sqrt{3} & -6 + 6\sqrt{3} & 0 & 18 - 6\sqrt{3}
\end{pmatrix},
\qquad
\widetilde{B}_2 :=
\begin{pmatrix}
4 - 2\sqrt{3} & 0 & 0 \\
0 & 1 + 2\sqrt{3} & -4 + 2\sqrt{3} \\
0 & -4 + 2\sqrt{3} & 2 - \sqrt{3}
\end{pmatrix}.
$$
Define the denominator-cleared polynomials $E_1 := 1296\,M_1$ and $\widetilde{S}_1 := 1296\,S_1$ in $\mathbb{Z}[\sqrt{3}][\mathbb{Z}_2 * \mathbb{Z}_2 * \mathbb{Z}_2]$ by
$$
E_1 := \sum_{i,j=0}^3 (\widetilde{A}_1)_{ij}\bigl(u_i^{(1,E)}\bigr)^* u_j^{(1,E)} + 6 \sum_{i,j=0}^2 (\widetilde{B}_1)_{ij}\bigl(u_i^{(1,O)}\bigr)^* u_j^{(1,O)},
$$
$$
\widetilde{S}_1 := \sum_{i,j=0}^3 (\widetilde{A}_2)_{ij}\bigl(u_i^{(2,E)}\bigr)^* u_j^{(2,E)} + 6 \sum_{i,j=0}^2 (\widetilde{B}_2)_{ij}\bigl(u_i^{(2,O)}\bigr)^* u_j^{(2,O)},
$$
and set $M_1 := \frac{1}{1296} E_1$ and $S_1 := \frac{1}{1296} \widetilde{S}_1$ in $\mathbb{Q}(\sqrt{3})[\mathbb{Z}_2 * \mathbb{Z}_2 * \mathbb{Z}_2]$.

### 3.3 Exact reduced-word expansion and polynomial identities
Expanding $E_1 = 1296\,M_1$ in the reduced-word basis of $\mathbb{Z}_2 * \mathbb{Z}_2 * \mathbb{Z}_2$ yields $41$ nonzero reduced words (grouped by Hermitian pairs and $2 \leftrightarrow 3$ symmetry):
$$
\begin{aligned}
1296\, M_1 &= 432\cdot 1 + (-108 + 208\sqrt{3})(a + b) \\
&\quad + (102 - 24\sqrt{3})(ab + ba) + (51 - 12\sqrt{3})(ac + ca - bc - cb) \\
&\quad + (108 - 56\sqrt{3})(aba + bab - aca + bcb) + 4\sqrt{3}(-abc + bac + cab - cba) \\
&\quad + (-36 + 24\sqrt{3})(abab + baba) + (18 - 12\sqrt{3})(acac + caca + bcbc + cbcb) \\
&\quad + (27 - 18\sqrt{3})(abac + caba - babc - cbab) + (33 - 18\sqrt{3})(abcb + bcba - acab - baca) \\
&\quad + (15 - 6\sqrt{3})(abca + acba - bacb - bcab) + (-30 + 12\sqrt{3})(cabc + cbac) \\
&\quad + 6(acbc + bcac + cacb + cbca).
\end{aligned}
$$
Direct term-by-term comparison across all $46$ reduced words of length $\le 4$ (verified both in pure integer $\mathbb{Z}[\sqrt{3}]$ arithmetic by `scripts/verify.py` and by Lean 4's kernel `decide` in `lean/TrineBound/Certificate.lean`) establishes two exact $\mathbb{Z}[\sqrt{3}]$-polynomial identities:

1. **Exact partition of unity:**
   $$
   E_1 + \sigma(E_1) + \sigma^2(E_1) = 1296 \cdot 1
   \qquad\Longrightarrow\qquad
   M_1 + M_2 + M_3 = \mathbb{I}.
   $$
2. **Exact margin identity:**
   $$
   E_1 - \widetilde{S}_1 = (864 - 648\sqrt{3})\cdot 1 + 648(a + b)
   \qquad\Longrightarrow\qquad
   M_1 - \frac{1}{2}\!\left(a + b - \Bigl(\sqrt{3} - \frac{4}{3}\Bigr)\mathbb{I}\right) = S_1.
   $$
   Applying the $*$-automorphism $\sigma$ and $\sigma^2$ immediately yields $M_2 - \frac{1}{2}(-a + c - \lambda\mathbb{I}) = \sigma(S_1)$ and $M_3 - \frac{1}{2}(-b - c - \lambda\mathbb{I}) = \sigma^2(S_1)$.

### 3.4 Exact positive definiteness of $\widetilde{A}_1, \widetilde{B}_1, \widetilde{A}_2, \widetilde{B}_2$ (Denominator-Cleared $\mathbb{Z}[\sqrt{3}]$ Identities and $\mathbb{Q}(\sqrt{3})$ SOS Weights)

#### Odd $3 \times 3$ blocks ($\widetilde{B}_1, \widetilde{B}_2$): direct $3$-term rank-one decompositions
With no auxiliary scaling factor, exact $\mathbb{Z}[\sqrt{3}]$ matrix identities give:
$$
\widetilde{B}_1 = (4 - 2\sqrt{3})\, e_0 e_0^T + (2 - \sqrt{3})(e_2 - 2 e_1)(e_2 - 2 e_1)^T + (-10 + 6\sqrt{3})\, e_1 e_1^T,
$$
$$
\widetilde{B}_2 = (4 - 2\sqrt{3})\, e_0 e_0^T + (2 - \sqrt{3})(e_2 - 2 e_1)(e_2 - 2 e_1)^T + (-7 + 6\sqrt{3})\, e_1 e_1^T.
$$
Every coefficient is strictly positive in $\mathbb{Z}[\sqrt{3}]$:
- $4 - 2\sqrt{3} > 0$ since $4^2 = 16 > 12 = 3 \cdot 2^2$;
- $2 - \sqrt{3} > 0$ since $2^2 = 4 > 3 = 3 \cdot 1^2$;
- $-10 + 6\sqrt{3} > 0$ since $3 \cdot 6^2 = 108 > 100 = 10^2$;
- $-7 + 6\sqrt{3} > 0$ since $3 \cdot 6^2 = 108 > 49 = 7^2$.

Dividing by $216$ ($= 1296 / 6$) yields the exact $\mathbb{Q}(\sqrt{3})$-weighted $3$-term Hermitian SOS expressions for the odd blocks of $M_1$ and $S_1$.

#### Even $4 \times 4$ blocks ($\widetilde{A}_1, \widetilde{A}_2$): exact fraction-free Bareiss $LDL^T$ over $\mathbb{Z}[\sqrt{3}]$
For a symmetric $4 \times 4$ matrix $G$ over $\mathbb{Z}[\sqrt{3}]$, fraction-free Bareiss elimination computes the working matrices $R^{(0)} = G$, $\Delta_{-1} := 1$, $\Delta_r := R^{(r)}_{rr}$, factor rows
$$
w_r := \bigl(\underbrace{0, \dots, 0}_{r},\; R^{(r)}_{r,r},\; R^{(r)}_{r,r+1},\; \dots,\; R^{(r)}_{r,3}\bigr) \in \mathbb{Z}[\sqrt{3}]^4,
$$
and Schur updates $R^{(r+1)}_{ij} = \bigl(\Delta_r R^{(r)}_{ij} - R^{(r)}_{ir} R^{(r)}_{rj}\bigr) / \Delta_{r-1} \in \mathbb{Z}[\sqrt{3}]$ ($i, j > r$), where $\Delta_r$ is the $(r+1)\times(r+1)$ leading principal minor of $G$.

Whenever $\Delta_0, \Delta_1, \Delta_2, \Delta_3 > 0$, we obtain **both**:
- A **denominator-cleared integer identity over $\mathbb{Z}[\sqrt{3}]$** (verified directly in Lean's kernel without division):
  $$
  s_G \cdot G \;=\; c_0\, w_0 w_0^T + c_1\, w_1 w_1^T + c_2\, w_2 w_2^T + c_3\, w_3 w_3^T,
  $$
  where $s_G := \Delta_0 \Delta_1 \Delta_2 \Delta_3 > 0$ and $(c_0, c_1, c_2, c_3) := (\Delta_1\Delta_2\Delta_3,\; \Delta_2\Delta_3,\; \Delta_0\Delta_3,\; \Delta_0\Delta_1) \in \mathbb{Z}[\sqrt{3}]_{>0}^4$; and
- Dividing by $1296\,s_G > 0$, the **exact rational-$\sqrt{3}$ SOS decomposition over $\mathbb{Q}(\sqrt{3})$**:
  $$
  \frac{1}{1296}\, G \;=\; \sum_{r=0}^3 d_r\, w_r w_r^T, \qquad d_r := \frac{c_r}{1296\,s_G} = \frac{1}{1296\,\Delta_{r-1}\Delta_r} \in \mathbb{Q}(\sqrt{3})_{>0}.
  $$
(Equivalently, strict positivity of the four leading principal minors $\Delta_0, \Delta_1, \Delta_2, \Delta_3 > 0$ certifies $\widetilde{A}_k \succ 0$ directly by Sylvester's criterion, and the Bareiss recurrence constructs the exact $LDL^T$ congruence explicitly.)

The exact $\mathbb{Z}[\sqrt{3}]$ Bareiss minors, scaling factor, weights, and factor rows for $\widetilde{A}_1$ and $\widetilde{A}_2$ are:

**Block $\widetilde{A}_1$:**
- Leading principal minors (all strictly positive):
  $$
  \begin{aligned}
  \Delta_0 &= 84 - 12\sqrt{3} && (84^2 = 7056 > 432 = 3 \cdot 12^2), \\
  \Delta_1 &= -18228 + 10800\sqrt{3} && (3 \cdot 10800^2 = 349{,}920{,}000 > 332{,}259{,}984 = 18228^2), \\
  \Delta_2 &= 1113984 - 642996\sqrt{3} && (1113984^2 = 1{,}240{,}960{,}352{,}256 > 1{,}240{,}331{,}568{,}048 = 3 \cdot 642996^2), \\
  \Delta_3 &= 123509961 - 71308080\sqrt{3} && (123509961^2 = 15{,}254{,}710{,}466{,}221{,}521 > 15{,}254{,}526{,}820{,}859{,}200 = 3 \cdot 71308080^2).
  \end{aligned}
  $$
- Scaling factor $s_{\widetilde{A}_1} = \Delta_0\Delta_1\Delta_2\Delta_3 = -1064829798820572975936 + 614779770993854907456\sqrt{3} > 0$.
- Integer $\mathbb{Z}[\sqrt{3}]_{>0}$ weights:
  $$
  \begin{aligned}
  c_0 &= -10162082026743561792 + 5867080793725382928\sqrt{3} > 0, \\
  c_1 &= 275140551017664 - 158852471073876\sqrt{3} > 0, \\
  c_2 &= 12941927604 - 7471998252\sqrt{3} > 0, \\
  c_3 &= -1919952 + 1125936\sqrt{3} > 0.
  \end{aligned}
  $$
- Factor rows $w_0, w_1, w_2, w_3 \in \mathbb{Z}[\sqrt{3}]^4$:
  $$
  \begin{aligned}
  w_0 &= \bigl(84 - 12\sqrt{3},\; -90 + 40\sqrt{3},\; -27 + 16\sqrt{3},\; 63 - 36\sqrt{3}\bigr), \\
  w_1 &= \bigl(0,\; -18228 + 10800\sqrt{3},\; -4098 + 2484\sqrt{3},\; 9270 - 5184\sqrt{3}\bigr), \\
  w_2 &= \bigl(0,\; 0,\; 1113984 - 642996\sqrt{3},\; -2227446 + 1285812\sqrt{3}\bigr), \\
  w_3 &= \bigl(0,\; 0,\; 0,\; 123509961 - 71308080\sqrt{3}\bigr).
  \end{aligned}
  $$

**Block $\widetilde{A}_2$:**
- Leading principal minors (all strictly positive):
  $$
  \begin{aligned}
  \Delta_0 &= -78 + 96\sqrt{3} && (3 \cdot 96^2 = 27648 > 6084 = 78^2), \\
  \Delta_1 &= 8916 - 4464\sqrt{3} && (8916^2 = 79{,}495{,}056 > 59{,}781{,}888 = 3 \cdot 4464^2), \\
  \Delta_2 &= 526320 - 302040\sqrt{3} && (526320^2 = 277{,}012{,}742{,}400 > 273{,}684{,}484{,}800 = 3 \cdot 302040^2), \\
  \Delta_3 &= 17017317 - 9814068\sqrt{3} && (17017317^2 = 289{,}589{,}077{,}878{,}489 > 288{,}947{,}792{,}145{,}872 = 3 \cdot 9814068^2).
  \end{aligned}
  $$
- Scaling factor $s_{\widetilde{A}_2} = \Delta_0\Delta_1\Delta_2\Delta_3 = -72587369559202680960 + 41908340963071944000\sqrt{3} > 0$.
- Integer $\mathbb{Z}[\sqrt{3}]_{>0}$ weights:
  $$
  \begin{aligned}
  c_0 &= 297152076226438080 - 171560790324793440\sqrt{3} > 0, \\
  c_1 &= 17849277579600 - 10305250696440\sqrt{3} > 0, \\
  c_2 &= -4153802310 + 2399159736\sqrt{3} > 0, \\
  c_3 &= -1981080 + 1204128\sqrt{3} > 0.
  \end{aligned}
  $$
- Factor rows $w_0, w_1, w_2, w_3 \in \mathbb{Z}[\sqrt{3}]^4$:
  $$
  \begin{aligned}
  w_0 &= \bigl(-78 + 96\sqrt{3},\; -18 + 34\sqrt{3},\; -27 + 16\sqrt{3},\; -9 + 12\sqrt{3}\bigr), \\
  w_1 &= \bigl(0,\; 8916 - 4464\sqrt{3},\; -2352 + 1494\sqrt{3},\; 810 - 522\sqrt{3}\bigr), \\
  w_2 &= \bigl(0,\; 0,\; 526320 - 302040\sqrt{3},\; 38268 - 22014\sqrt{3}\bigr), \\
  w_3 &= \bigl(0,\; 0,\; 0,\; 17017317 - 9814068\sqrt{3}\bigr).
  \end{aligned}
  $$

Thus both $M_1$ and $S_1$ are explicit sums of $7$ positively weighted Hermitian squares $\sum_{r=1}^7 d_r X_r^* X_r$ with $d_r \in \mathbb{Q}(\sqrt{3})_{>0}$ ($4$ from the even block and $3$ from the odd block). Applying the $*$-automorphism $\sigma$ and $\sigma^2$ transports both decompositions to $M_2, M_3$ and $\sigma(S_1), \sigma^2(S_1)$. This completes the proof of Theorem 2. $\square$

---

## 4. Boundary Between Lean 4 Machine Verification and Handwritten Reduction

- **Formally machine-checked in Lean 4 (`lean/TrineBound/`, `leanprover/lean4:v4.36.0`, zero Mathlib, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`):**
  - Exact $\mathbb{Z}[\sqrt{3}]$ arithmetic and soundness of integer positivity `Z3.isPos` into any ordered ring with $\sqrt{3}$ (`TrineBound/Z3.lean`).
  - Free product $\mathbb{Z}_2 * \mathbb{Z}_2 * \mathbb{Z}_2$, canonical normal form of $\mathbb{Z}[\sqrt{3}]$-polynomials, cyclic signed $*$-automorphism $\sigma$, and universal evaluation homomorphism into any unital associative real `StarAlgebra` (`TrineBound/FreeGroup.lean`).
  - Kernel `decide` verification of the $41$-term expansions of $E_1 = 1296\,M_1$ and $\widetilde{S}_1 = 1296\,S_1$, the exact $46$-word partition-of-unity and margin identities, the Bareiss $\mathbb{Z}[\sqrt{3}]$ SOS identities for $\widetilde{A}_1, \widetilde{A}_2$, the direct $3$-term SOS identities for $\widetilde{B}_1, \widetilde{B}_2$, and strict positivity of all scales and weights (`TrineBound/Certificate.lean`).
  - The three universal operator/functional theorems `universal_trine_povm`, `prior_weighted_trine_bound`, and `conjecture_6_3_trine_bound` over any `OrderedFieldWithSqrt3` and `StarAlgebra` with supplied self-adjoint involutions and positive linear functionals (`TrineBound/Main.lean`).
- **Handwritten mathematical reduction (Section 2 above, not formalized in Lean):**
  - Instantiating the real $*$-algebra as $M_d(\mathbb{C})$ with real scalars and conjugate transpose, constructing the pairwise spectral sign involutions $W(A_i - A_j)$ (with $+1$ on the kernel), verifying $\operatorname{Re}\operatorname{Tr}(W(A_i - A_j)(A_i - A_j)) = \|A_i - A_j\|_1$, showing matrix positivity of $M_1, M_2, M_3$ via rank-one functionals $\varphi_{|v\rangle\langle v|}$, and linking the feasible POVM score to the optimal discrimination success $\mathsf{S}_\rho(w)$ and hence to $B_w$ and $\beta$.
