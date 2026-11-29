# Proof of the Rank-One KCBS Pentagon Bound in Arbitrary Dimension (Conjecture 2 of Shengjun Wu, arXiv:2611.24604v1)

## 1. Problem Context, Scope, and Main Results

In *Measurement-order dependence bounds uncertainty, contextuality, steering, and Bell nonlocality* (**Shengjun Wu, arXiv:2611.24604v1, Nov 18, 2026**), two principal open problems are formulated:

1. **Conjecture 2 (Pentagon / KCBS Bound):** For orthogonal projectors $P_0, \dots, P_4$ of arbitrary rank on $\mathbb{C}^d$ satisfying $P_i P_{i+1} = 0$ (indices mod $5$),
   $$\lambda_{\max}\!\left(\sum_{i=0}^4 P_i\right) - 2 \le \max_{i \in \mathbb{Z}/5\mathbb{Z}} \mathcal{T}(P_i, P_{i+2}) \, \mathcal{T}(P_{i+1}, P_{i+3}),$$
   where $\mathcal{T}(P, Q) = \|[P, Q]\|_{\mathrm{op}}$ is the total-variation measurement-order score of the binary projective measurements $\{P, I - P\}$ and $\{Q, I - Q\}$.
   - Wu's **Theorem 10** proves this for **qutrit configurations** (rank-one projectors on $\mathbb{C}^3$), relying on Gauss's *pentagramma mirificum* equality $z_{i+3} = (1 - z_i)(1 - z_{i+1})$. While a 3D qutrit configuration retains this equality when embedded into higher dimensions, general rank-one orthogonal pentagons in dimension $d \ge 4$ need not lie in a 3D subspace and need not satisfy that equality.
   - Even the **rank-one case in arbitrary dimension $d \ge 4$** was left open in v1 (with numerical checks on $4 \times 10^5$ random rank-one Gram matrices).

2. **Open Problem Eq. (20) (Hilbert–Schmidt Grothendieck Inequality, Proposition 2):** For every real $n \times m$ matrix $M$ ($n, m \ge 4$) and all unit vectors $u_x, v_y \in \mathbb{R}^r$,
   $$\left\| \sum_{x=1}^n \sum_{y=1}^m M_{xy} u_x v_y^T \right\|_F \le \beta_C(M) := \max_{s \in \{\pm 1\}^n,\; t \in \{\pm 1\}^m} s^T M t.$$

### Exact Scope of This Work

- **Resolved:** We completely prove and machine-verify the **rank-one projector case of Wu's v1 Conjecture 2 in arbitrary (finite or infinite) Hilbert space dimension**, extending the single-index estimate in Eq. (27) of Theorem 10 beyond $\mathbb{C}^3$ (not every qutrit identity of Theorem 10).
- **Still Open (Not Resolved Here):** **Arbitrary higher-rank projectors** ($\operatorname{rank}(P_i) \ge 2$) in Conjecture 2 and **Open Problem Eq. (20)** remain **open** and are not resolved here; Section 3 summarizes the structural observations and finite-sample numerical sanity checks shipped in [`scripts/verify_numerical.py`](scripts/verify_numerical.py).

---

### Main Theorem Resolved Here (Proved & Machine-Verified in Standalone Lean 4)

> **Theorem 1 (Single-Index Rank-One KCBS Pentagon Bound in Arbitrary Hilbert Space).**
> Let $\mathcal{H}$ be any complex inner product space (of arbitrary finite or infinite dimension), and let $v_0, v_1, v_2, v_3, v_4 \in \mathcal{H}$ be unit vectors with $\langle v_i, v_{i+1} \rangle = 0$ for all $i \in \mathbb{Z}/5\mathbb{Z}$. Let $P_i = |v_i\rangle\langle v_i|$ be the rank-one orthogonal projectors, let $z_i = |\langle v_i, v_{i+2} \rangle|^2 \in [0, 1]$ be the chord overlaps, and let $\mathcal{T}_i = \|[P_i, P_{i+2}]\|_{\mathrm{op}} = \sqrt{z_i(1 - z_i)}$.
>
> If $k \in \mathbb{Z}/5\mathbb{Z}$ minimizes the chord overlap ($z_k = \min_{j} z_j$), then for **every** unit vector $\psi \in \mathcal{H}$:
> $$\left\langle \psi \middle| \sum_{i=0}^4 P_i \middle| \psi \right\rangle - 2 = \sum_{i=0}^4 |\langle v_i, \psi \rangle|^2 - 2 \;\le\; \mathcal{T}_{k+2} \, \mathcal{T}_{k+3} \;\le\; \max_{i \in \mathbb{Z}/5\mathbb{Z}} \mathcal{T}_i \, \mathcal{T}_{i+1}.$$
> Moreover, the inequality is sharp: the standard real 3D KCBS pentagon (azimuths $4\pi j/5$, common height $5^{-1/4}$) and state $\psi = e_3$ satisfy all hypotheses and attain exact equality $\sum_{i=0}^4 |\langle v_i, \psi \rangle|^2 - 2 = \sqrt{5} - 2 = \max_i (\mathcal{T}_i \mathcal{T}_{i+1})$.

**Machine verification and mathematical bridge:** Every step of Theorem 1—including the commutator operator-norm characterization (`rank_one_commutator_norm_sq_le`, `rank_one_commutator_attained`), all degenerate boundary cases, the single-index and maximum bounds (`kcbs_pentagon_single_index_bound`, `wu_conjecture_2_rank_one`), the scalar KCBS identity (`kcbs_optimum_equality`), and the explicit 3D real pentagon sharpness witness (`wu_conjecture_2_rank_one_sharp` in `Vec3 K`)—is formally verified in standalone pure Lean 4.36.0 in [`lean/Verify.lean`](lean/Verify.lean) with zero `sorry`, zero `native_decide`, zero external dependencies, zero warnings under `-DwarningAsError=true`, and only standard kernel axioms `[propext, Classical.choice, Quot.sound]`.

Because `lean/Verify.lean` uses self-contained scalar (`RealSqrtField`) and inner-product (`ComplexInnerSpace`) interfaces rather than an external Hilbert-space operator library, the connection to standard Hilbert-space rank-one orthogonal projectors is a standard mathematical bridge (not separately formalized): choosing a unit generator $v_i \in \operatorname{ran}(P_i)$ for each rank-one orthogonal projector converts adjacent zero products $P_i P_{i+1} = 0$ into $\langle v_i, v_{i+1} \rangle = 0$; the operator sum $\sum_{i=0}^4 P_i$ acts on the at-most-five-dimensional subspace $\operatorname{span}\{v_0,\dots,v_4\}$ and vanishes on its orthogonal complement, so the spectral formulation imposes no ambient dimension or completeness assumption.

---

## 2. Complete Proof of Theorem 1

### Step 1: Operator Norm of the Rank-One Commutator (`rank_one_commutator_norm_sq_le`, `rank_one_commutator_attained`)

For unit vectors $u, v \in \mathcal{H}$ with $g = \langle u, v \rangle$ and $z = |g|^2 \in [0, 1]$, and any $w \in \mathcal{H}$ with $a = \langle u, w \rangle$, $b = \langle v, w \rangle$:
$$[P_u, P_v] w = (b g) u - (a \bar{g}) v.$$
Direct expansion of the inner product gives
$$\|[P_u, P_v] w\|^2 = z \big(|a|^2 + |b|^2 - 2\operatorname{Re}(\bar{a} g b)\big).$$
- If $z = 1$, then $\|u - \bar{g} v\|^2 = 2 - 2z = 0$, so by Cauchy–Schwarz $|a - gb|^2 = |\langle u - \bar{g}v, w\rangle|^2 = 0$, whence $|a|^2 + |b|^2 - 2\operatorname{Re}(\bar{a}gb) = |a - gb|^2 = 0$.
- If $z < 1$, let $p = (a - gb) u + (b - \bar{g}a) v$. Direct expansion gives $\|p\|^2 = (1 - z) E$ and $\langle w, p \rangle = E$, where $E = |a|^2 + |b|^2 - 2\operatorname{Re}(\bar{a}gb)$. Therefore
  $$0 \le \|(1 - z) w - p\|^2 = (1 - z)\big((1 - z)\|w\|^2 - E\big) \implies E \le (1 - z)\|w\|^2.$$
Hence $\|[P_u, P_v] w\|^2 \le z(1 - z) \|w\|^2$ for all $w \in \mathcal{H}$. Evaluating at the unit vector $w = u$ yields $\|[P_u, P_v] u\|^2 = z(1 - z)$, proving $\|[P_u, P_v]\|_{\mathrm{op}} = \sqrt{z(1 - z)}$.

---

### Step 2: 5-Star Reordering, Four-Vector Principal Minors, and Reduction to a Real 5-Cycle Form

Fix $k \in \mathbb{Z}/5\mathbb{Z}$ minimizing $z_k = \min_j z_j$, and reorder the five vectors along the **5-star cycle** starting at $v_k$:
$$(u_0, u_1, u_2, u_3, u_4) := (v_k,\; v_{k+2},\; v_{k+4},\; v_{k+1},\; v_{k+3}).$$
In this ordering, non-adjacent pairs in the 5-star are orthogonal ($\langle u_0, u_2\rangle = \langle u_0, u_3\rangle = \langle u_1, u_3\rangle = \langle u_1, u_4\rangle = \langle u_2, u_4\rangle = 0$), while the five cyclic edges carry the five chord inner products:
$$g_j = \langle u_j, u_{j+1} \rangle, \qquad a_{j+1} = |g_j|, \qquad x_{j+1} = |g_j|^2 \in [0, 1] \qquad (j \in \mathbb{Z}/5\mathbb{Z}).$$
In particular:
- $x_1 = z_k = \min(x_1, x_2, x_3, x_4, x_5)$,
- $u := x_2 = z_{k+2}$ and $v := x_5 = z_{k+3}$, so $T := \mathcal{T}_{k+2} \mathcal{T}_{k+3} = \sqrt{u(1 - u)v(1 - v)}$.

**Four-Vector Principal Minor Lemma (`four_vector_minor`):**
For any four consecutive 5-star vertices $(u_j, u_{j+1}, u_{j+2}, u_{j+3})$, define the complementary residuals
$$w_2 = u_{j+1} - \langle u_j, u_{j+1} \rangle u_j, \qquad w_3 = u_{j+2} - \langle u_{j+3}, u_{j+2} \rangle u_{j+3}.$$
Then $\|w_2\|^2 = 1 - x_{j+1}$, $\|w_3\|^2 = 1 - x_{j+3}$, and $\langle w_2, w_3 \rangle = \langle u_{j+1}, u_{j+2} \rangle$ (all cross terms vanish by orthogonality). Cauchy–Schwarz immediately yields the five generalized *pentagramma mirificum* inequalities:
$$d_m := (1 - x_m)(1 - x_{m+2}) - x_{m+1} \ge 0 \qquad (m \in \mathbb{Z}/5\mathbb{Z}).$$
(For 3D qutrit configurations these hold with equality; in arbitrary dimension $\mathcal{H}$ they hold as inequalities.)

**Upper Comparison to the Real 5-Cycle Quadratic Form:**
For any unit vector $\psi \in \mathcal{H}$, let $c_j = \langle u_j, \psi \rangle$, $r_j = |c_j|$, $S = \sum_{j=0}^4 |c_j|^2 = \sum_{j=0}^4 r_j^2$, and $w = \sum_{j=0}^4 c_j u_j$. Then $\langle w, \psi \rangle = S$, so Cauchy–Schwarz gives
$$S^2 = |\langle w, \psi \rangle|^2 \le \|w\|^2 \|\psi\|^2 = \|w\|^2.$$
Expanding $\|w\|^2$ along the 5-star and applying $\operatorname{Re}(\bar{c}_j c_{j+1} g_j) \le a_{j+1} r_j r_{j+1}$ gives the real upper comparison
$$\|w\|^2 \le S + 2\sum_{j=0}^4 a_{j+1} r_j r_{j+1}.$$
It therefore suffices to prove that for all real $r_0, \dots, r_4 \in \mathbb{R}$,
$$2(a_1 r_0 r_1 + a_2 r_1 r_2 + a_3 r_2 r_3 + a_4 r_3 r_4 + a_5 r_4 r_0) \le (1 + T)(r_0^2 + r_1^2 + r_2^2 + r_3^2 + r_4^2).$$
Indeed, this yields $S^2 \le \|w\|^2 \le (2 + T) S$. If $S = 0$, then $S - 2 = -2 \le 0 \le T$ holds immediately; if $S > 0$, dividing both sides of $S^2 \le (2 + T) S$ by $S$ gives $S \le 2 + T$, i.e., $S - 2 \le T$.

---

### Step 3: Degenerate Boundary Cases ($T = 0$)

If $u \in \{0, 1\}$ or $v \in \{0, 1\}$, we prove directly that $2\sum_{j=0}^4 a_{j+1} r_j r_{j+1} \le \sum_{j=0}^4 r_j^2$:
- **Zero edge ($u = 0$, i.e. $g_1 = 0$, or symmetrically $v = 0$, i.e. $g_4 = 0$):** Removing the zero edge breaks the 5-star into a 5-vertex path (forest) $u_2 - u_3 - u_4 - u_0 - u_1$. Choosing unit phases $\omega_2 = 1$ and $\omega_{j+1} = -\overline{\hat{g}_j}\omega_j$ along the path (where $\hat{g}_j = g_j / |g_j|$ for $g_j \neq 0$, and $1$ otherwise) gives $\operatorname{Re}(\overline{\omega_j}\omega_{j+1} g_j) = -a_{j+1}$ on every edge. Setting $c_j = r_j \omega_j$ in $0 \le \|\sum c_j u_j\|^2$ immediately gives $0 \le \sum r_j^2 - 2\sum a_{j+1} r_j r_{j+1}$.
- **Unit edge ($u = 1$, i.e. $x_2 = 1$, or symmetrically $v = 1$):** From $d_1 = (1 - x_1)(1 - x_3) - x_2 \ge 0$ with $x_2 = 1$, we get $x_1 = x_3 = 0$ (hence $a_1 = a_3 = 0$, $a_2 = 1$), and $d_4 \ge 0$ gives $x_4 + x_5 \le 1$. Thus
  $$\sum_{j=0}^4 r_j^2 - 2(r_1 r_2 + a_4 r_3 r_4 + a_5 r_4 r_0) = (r_1 - r_2)^2 + (r_3 - a_4 r_4)^2 + (r_0 - a_5 r_4)^2 + (1 - x_4 - x_5) r_4^2 \ge 0.$$

---

### Step 4: Exact $5 \times 5$ Cyclic Cholesky SOS (`cholesky5_identity`, `five_cycle_quad_nonneg_of_gt_one`)

Now assume $u, v \in (0, 1)$, so $T = \sqrt{u(1-u)v(1-v)} > 0$ and $\lambda := 1 + T > 1$.
Let $H_0$ denote the symmetric $5 \times 5$ **weighted adjacency matrix** of the 5-star cycle, with zero diagonal and cyclic off-diagonal edge weights $(H_0)_{j, j+1} = (H_0)_{j+1, j} = a_{j+1}$ ($j \in \mathbb{Z}/5\mathbb{Z}$), so that $r^T (\lambda I - H_0) r = \lambda \sum_{j=0}^4 r_j^2 - 2\sum_{j=0}^4 a_{j+1} r_j r_{j+1}$. (Here $H_0$ is the weighted adjacency matrix, not the Gram matrix $I + H_0$.)

The leading principal minors of $\lambda I - H_0$ are:
- $D_1 = \lambda > 0$,
- $D_2 = \lambda^2 - x_1 > 0$ (since $\lambda > 1 \ge x_1$),
- $D_3 = \lambda(\lambda^2 - x_1 - x_2) > 0$ (since $d_1 \ge 0 \implies x_1 + x_2 \le 1 - x_3(1 - x_1) \le 1 < \lambda^2$),
- $D_4 = \lambda^4 - (x_1 + x_2 + x_3)\lambda^2 + x_1 x_3 = (\lambda^2 - 1)(\lambda^2 + 1 - x_1 - x_2 - x_3) + d_1 > 0$,
- $D_5 = p(\lambda) := \lambda^5 - S_1 \lambda^3 + S_2 \lambda - 2 P$, where $S_1 = \sum x_k$, $S_2 = \sum x_k x_{k+2}$, $P = a_1 a_2 a_3 a_4 a_5 = \sqrt{x_1 x_2 x_3 x_4 x_5}$.

Sequential elimination of $r_0, r_1, r_2, r_3$ yields the **exact algebraic sum-of-squares identity**:
$$\lambda \sum_{j=0}^4 r_j^2 - 2\sum_{j=0}^4 a_{j+1} r_j r_{j+1} = \frac{L_1^2}{D_1} + \frac{L_2^2}{D_1 D_2} + \frac{L_3^2}{D_2 D_3} + \frac{L_4^2}{D_3 D_4} + \frac{D_5}{D_4} r_4^2,$$
where
$$L_1 = D_1 r_0 - a_1 r_1 - a_5 r_4, \quad L_2 = D_2 r_1 - a_2 D_1 r_2 - a_1 a_5 r_4,$$
$$L_3 = D_3 r_2 - a_3 D_2 r_3 - a_1 a_2 a_5 r_4, \quad L_4 = D_4 r_3 - (a_4 D_3 + a_1 a_2 a_3 a_5) r_4.$$
Since $D_1, D_2, D_3, D_4 > 0$, the quadratic form bound reduces to the single scalar polynomial inequality
$$p(1 + T) \ge 0.$$

---

### Step 5: Elementary Proof of $p(1 + T) \ge 0$ (`five_cycle_char_poly_nonneg`)

Hold $u = x_2 \in (0, 1)$, $v = x_5 \in (0, 1)$, and $x_1 \in [0, \min(u, v, (1-u)(1-v))]$ fixed. Notice that $T = \sqrt{u(1-u)v(1-v)}$ and $\lambda = 1 + T$ are **completely independent** of $(x_3, x_4)$.

Let $x_1^* = (1 - u)(1 - v)$, $D = 1 - x_1^* = u + v - uv > 0$, and define the $\mathbb{C}^3$-lifted point
$$x_3^* = \frac{(1 - u) v}{D}, \qquad x_4^* = \frac{(1 - v) u}{D}.$$
Set $w = u \sqrt{x_1 \frac{1-v}{1-u}}$ and $w' = v \sqrt{x_1 \frac{1-u}{1-v}}$ (so $w w' = u v x_1$, and $w x_3^* = w' x_4^*$). By AM–GM:
$$2 P = 2\sqrt{(w x_3)(w' x_4)} \le w x_3 + w' x_4,$$
with **exact equality** at $(x_3, x_4) = (x_3^*, x_4^*)$ (and also at $x_1 = 0$). Therefore
$$p(\lambda; x_1, u, x_3, x_4, v) \ge L(x_3, x_4) := C - A x_3 - B x_4,$$
where $C = \lambda^5 - (u + v + x_1)\lambda^3 + uv\lambda$, $A = \lambda(\lambda^2 - v - x_1) + w$, and $B = \lambda(\lambda^2 - u - x_1) + w'$.

By $d_2, d_3 \ge 0$ and $x_3, x_4 \ge 0$, the point $(x_3, x_4)$ lies in the 2D convex quadrilateral
$$\mathcal{Q} = \{ (x_3, x_4) \in \mathbb{R}_{\ge 0}^2 : x_3 + (1 - u) x_4 \le 1 - u,\; (1 - v) x_3 + x_4 \le 1 - v \},$$
whose four vertices are $(0, 0)$, $(1 - u, 0)$, $(0, 1 - v)$, and $(x_3^*, x_4^*)$ (explicitly triangulated along the diagonal from $(0, 0)$ to $(x_3^*, x_4^*)$ in `quad_linear_nonneg`). It therefore suffices to verify $L \ge 0$ at all four vertices:

1. **Vertex $(0, 0)$ (`vertex0_nonneg`):** Since $x_1 \le (1-u)(1-v) = 1 - u - v + uv$, we have $u + v + x_1 \le 1 + uv$, so
   $$L(0, 0) = C \ge \lambda(\lambda^2 - 1)(\lambda^2 - uv) \ge 0.$$

2. **Vertex $(1 - u, 0)$ (`vertex1_nonneg`, and $(0, 1 - v)$ by $u \leftrightarrow v$ symmetry):**
   $$L(1 - u, 0) = \lambda\big(T(2+T)(1 - v - x_1) + T^2(2+T)^2 - x_1 u\big) - u\sqrt{x_1 x_1^*}.$$
   - **Subcase A1 ($x_1^* \le v$):** Using $x_1 \le x_1^*$ gives
     $$L(1 - u, 0) \ge (2+T)\big(T u(1-v) + 2T^2 - u x_1^*\big) = (2+T) u(1-v)\big(T - (1-u)(1-2v)\big).$$
     If $1 - 2v \le 0$ this is immediate; if $1 - 2v > 0$, then $(1-u)(1-v) \le v \implies u(1-v) \ge 1 - 2v$, so
     $$(1-v)\big(T^2 - (1-u)^2(1-2v)^2\big) = (1-u)\Big(v(1-v)\cdot u(1-v) - (1-u)(1-v)(1-2v)^2\Big) \ge (1-u) v^2(1-2v) \ge 0.$$
   - **Subcase A2 ($v \le x_1^*$):** Here $1 - 2v \ge u(1 - v) \ge 0$, $u v \le \sqrt{u} T$, $u\sqrt{x_1 x_1^*} \le \sqrt{u} T$, and $T \ge \sqrt{u} v$. Hence
     $$(1 - 2v) + 2T \ge 1 - 2v + 2\sqrt{u} v = \sqrt{u} + (1 - \sqrt{u})(1 - 2v) \ge \sqrt{u},$$
     and therefore
     $$L(1 - u, 0) \ge T\big(\lambda \cdot 2(1 - 2v + 2T - \sqrt{u}) + T\sqrt{u}\big) \ge 0.$$

3. **Vertex $(x_3^*, x_4^*)$ (`vertex3_nonneg`):** Because AM–GM is exact at $(x_3^*, x_4^*)$, $L(x_3^*, x_4^*) = p(\lambda; x_1, u, x_3^*, x_4^*, v)$. Direct algebraic factorization gives the exact identity
   $$D \cdot L(x_3^*, x_4^*) = T^2(2+T)^2\big(D(1+T) - (1-T)\big) + (x_1^* - x_1)(1+T)\big(D T(2+T) + uv\big) + 2\big(T^2 - D P^*\big),$$
   where $P^* = \sqrt{x_1 u x_3^* x_4^* v} \le T^2 / D$.
   - **Subcase B1 ($D(1+T) \ge 1 - T$):** All three terms are manifestly nonnegative.
   - **Subcase B2 ($D(1+T) < 1 - T$):** By $u \leftrightarrow v$ symmetry, assume $u \le v$ (so $x_1 \le u$). Set $s = \sqrt{x_1^*} = \sqrt{(1-u)(1-v)} \in (0, 1)$ and $q = \sqrt{uv} \in (0, 1)$. Then $T = s q$, $D = 1 - s^2$, and **combining AM–GM on both complementary pairs** $(1-u, 1-v)$ and $(u, v)$ gives
     $$(1 - u) + (1 - v) \ge 2\sqrt{(1-u)(1-v)} = 2s, \qquad u + v \ge 2\sqrt{uv} = 2q,$$
     whose sum is $2 \ge 2(s + q)$, hence $s + q \le 1$. Moreover, $q(2 - s^2) \le s$ (from $D(1+T) < 1-T$), and $2v \ge u + v = 1 - s^2 + q^2 \implies u(1 - s^2 + q^2) \le 2 q^2$. Dropping the nonnegative third term, the inequality reduces to (`caseB_two_var`):
     $$\big(s^2(1 - s^2) - q^2(2 - s^2)\big)(1 + sq)\big((1 - s^2)s(2 + sq) + q\big) \ge (1 - s^2 + q^2) s^3 q (2 + sq)^2 \big(s - q(2 - s^2)\big).$$
     This follows in four lines:
     1. $q \le s(1 - s^2)$ (for $s^2 + s \le 1$, $(1 - s^2)(2 - s^2) = 1 + (1 - s - s^2)(1 + s - s^2) \ge 1$; for $s^2 + s \ge 1$, $q \le 1 - s \le s(1+s)(1-s)$).
     2. $s^2(1 - s^2) - q^2(2 - s^2) = s(1 - s^2)(s - q(2 - s^2)) + q(2 - s^2)(s(1 - s^2) - q) \ge s(1 - s^2)(s - q(2 - s^2))$.
     3. $1 - s^2 + q^2 \le 1 - s^2 + (1 - s)^2 = 2(1 - s)$, and $(2 + sq)^2 \le \frac{9}{2}(1 + sq)$ since $sq \le s(1-s) \le \frac{1}{4}$.
     4. It remains to check $2s(1+s)(1-s^2) \ge q(9s^2 - 1 - s)$. When $9s^2 - 1 - s > 0$, using $q \le 1 - s$ yields
        $$2s(1+s)(1-s^2) - (1-s)(9s^2 - 1 - s) = (1 - s)\big(2s(1 - s)^2 + s(1 - s) + 1\big) > 0.$$

This completes the proof of $p(1 + T) \ge 0$ and hence Theorem 1. $\blacksquare$

---

## 3. Status of the Remaining Open Questions in Wu (arXiv:2611.24604v1)

Both problems below remain **open** and are **not resolved** in this repository. All numerical figures below are reproduced verbatim by the deterministic script [`scripts/verify_numerical.py`](scripts/verify_numerical.py) (fixed seed `20261129`).

### 3.1 Higher-Rank Conjecture 2 (Arbitrary Rank Projectors $P_0, \dots, P_4$ on $\mathbb{C}^d$, $\operatorname{rank}(P_i) \ge 2$)
- **Obstruction to naive rank-one compression:** Given a principal unit eigenvector $|\psi\rangle$ of $\sum_{i=0}^4 P_i$, define the compressed projectors by $Q_i = P_i |\psi\rangle\langle\psi| P_i / \|P_i |\psi\rangle\|^2$ when $P_i |\psi\rangle \neq 0$, and $Q_i = 0$ when $P_i |\psi\rangle = 0$. This preserves $\langle \psi | \sum Q_i | \psi \rangle = \lambda_{\max}(\sum P_i)$ and adjacent orthogonality $Q_i Q_{i+1} = 0$, **but** $\mathcal{T}(Q_i, Q_{i+2})$ can strictly exceed $\mathcal{T}(P_i, P_{i+2})$ when $P_i, P_{i+2}$ have multiple distinct principal angles. Thus extending our rank-one proof to arbitrary rank requires a genuinely multi-block (Jordan-angle) argument rather than rank-one compression.
- **Shipped finite-sample sanity check (`scripts/verify_numerical.py`, check `[4]`):** Across `360` exact random higher-rank orthogonal pentagons in $\mathbb{C}^d$ (`120` each for $d=5$ ranks $(2,1,2,1,1)$, $d=6$ ranks $(2,1,2,1,2)$, and $d=7$ ranks $(2,2,2,2,2)$, with maximum adjacent orthogonality error `8.19e-16`), we observed `max(V - rhs) = -0.02542798` (`max(V / rhs) = 0.89555173`, zero violations), while the naive compression obstruction $\mathcal{T}(Q_i, Q_{i+2}) / \mathcal{T}(P_i, P_{i+2}) > 1$ occurred `585` times (reaching ratio `2.6910`).

### 3.2 Open Problem Eq. (20) (Hilbert–Schmidt Grothendieck Inequality for $n, m \ge 4$)
- **Convex-minimax / SDP reformulation:** For fixed $M \in \mathbb{R}^{n \times m}$ and unit vectors $v_1, \dots, v_m \in \mathbb{R}^r$, let $w_x = \sum_{y=1}^m M_{xy} v_y$. Taking the infimum over the open probability simplex gives
  $$\max_{\|u_x\| = 1} \left\| \sum_{x,y} M_{xy} u_x v_y^T \right\|_F^2 = \inf_{\alpha_x > 0,\; \sum \alpha_x = 1} \lambda_{\max}\!\left( \sum_{x=1}^n \frac{1}{\alpha_x} w_x w_x^T \right) = \min_{D \text{ diag},\; D \succeq M G_B M^T} \operatorname{Tr}(D).$$
  *(Note: the infimum over the open simplex need not be attained in the interior when some row $w_x = 0$; e.g., for $M$ with only $M_{11} = 1$ nonzero, the inner objective is $1/\alpha_1 > 1$ throughout the open simplex and approaches its infimum $1$ at the boundary $\alpha_1 \to 1^-$.)*
- **Shipped finite-sample floating-point LP sanity check (`scripts/verify_numerical.py`, check `[5]`):** For fixed sampled unit-vector frames $(U, V)$ and unit-Frobenius diagonal weights $W$ in $\mathbb{R}^r$, we maximize $\langle M, U W V^T \rangle$ subject to the enumerated sign constraints $s^T M t \le 1$ ($s \in \{\pm 1\}^n, t \in \{\pm 1\}^m$) using SciPy's HiGHS LP solver in floating point, asserting that every LP solve succeeds. This is a finite-sample floating-point sanity check (not a global certificate). Across `30` trials per configuration (`120/120` LPs succeeded), the observed maxima were:
  - `(4x4, r=2)`: `0.99282361`, `(4x4, r=3)`: `0.94820468`,
  - `(5x5, r=2)`: `0.99972712`, `(5x5, r=3)`: `0.92980637`.
  No violation of Eq. (20) was observed; the inequality for $n, m \ge 4$ remains open.
