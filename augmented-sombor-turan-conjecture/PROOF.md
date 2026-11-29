# Complete Proof of the Augmented Sombor Index Turán Conjecture
**(Xu–Das–Bera Conjecture 4.1, arXiv:2606.26509, July 2026)**

---

## 1. Statement of the Main Result

For a simple graph $G = (V, E)$ of order $n = |V| \ge 3$ containing no isolated edge (i.e., no connected component isomorphic to $P_2$, equivalently $d_G(u) + d_G(v) \ge 3$ for every edge $uv \in E(G)$), the **Augmented Sombor index** ($\operatorname{ASO}$) is defined by

$$\operatorname{ASO}(G) = \sum_{uv \in E(G)} h\bigl(d_G(u),\, d_G(v)\bigr), \qquad h(x, y) = \sqrt{\frac{x^2 + y^2}{x + y - 2}}.$$

For integers $n \ge 3$ and $k \ge 2$ (with no upper bound on $k$), a graph $G$ of order $n$ is **$k$-partite** if it admits a proper $k$-coloring $c : V(G) \to \{1, \dots, k\}$ (empty color classes allowed). The **Turán graph** $T_n(k)$ is the complete $k$-partite graph of order $n$ whose $k$ part sizes differ by at most $1$; writing $n = kq + r$ with $q = \lfloor n/k \rfloor$ and $r = n \bmod k \in \{0, \dots, k - 1\}$, $T_n(k)$ has $r$ parts of size $q + 1$ and $k - r$ parts of size $q$. In particular, when $k = n$ we have $(q, r) = (1, 0)$ (all $n$ parts of size $1$), and when $k > n$ we have $(q, r) = (0, n)$ ($n$ parts of size $1$ and $k - n$ empty parts); in both cases $T_n(k) \cong K_n$.

### Theorem (Resolution of Xu–Das–Bera Conjecture 4.1)

Let $n \ge 3$ and $k \ge 2$. For every $k$-partite simple graph $G$ of order $n$ containing no isolated edge,

$$\operatorname{ASO}(G) \le \operatorname{ASO}\bigl(T_n(k)\bigr) = r(k - r)(q + 1)q\sqrt{\frac{(n - q - 1)^2 + (n - q)^2}{2n - 2q - 3}} + \binom{r}{2}(q + 1)^2 \frac{n - q - 1}{\sqrt{n - q - 2}} + \binom{k - r}{2}q^2 \frac{n - q}{\sqrt{n - q - 1}},$$

where $q = \lfloor n/k \rfloor$, $r = n \bmod k$, and any term whose integer prefactor vanishes is understood to be $0$. Moreover, **equality holds if and only if $G \cong T_n(k)$**.

> **Remark on the displayed formula in arXiv:2606.26509 (Section 4, Conjecture 4.1).**
> The structural statement of Conjecture 4.1—that $T_n(k)$ uniquely maximizes $\operatorname{ASO}$ among all $k$-partite graphs of order $n$—is **true**. However, the explicit formula printed in the paper contains two typographical errors:
> 1. In the first term, the denominator inside the square root was printed as $n - 2$ instead of $(n - \lceil n/k \rceil) + (n - \lfloor n/k \rfloor) - 2 = 2n - \lceil n/k \rceil - \lfloor n/k \rfloor - 2 = 2n - 2q - 3$ (when $r \ge 1$).
> 2. In the third term, the square root was omitted from the denominator $n - \lfloor n/k \rfloor - 1$; since an edge between two parts of size $q$ connects two vertices of degree $d = n - q$, its weight is $h(d, d) = \sqrt{2d^2 / (2d - 2)} = d / \sqrt{d - 1} = (n - q) / \sqrt{n - q - 1}$.
>
> For example, for $T_6(3) = K_{2,2,2}$ ($n = 6, k = 3, q = 2, r = 0$), all $12$ edges connect vertices of degree $4$, so $\operatorname{ASO}(T_6(3)) = 12 \cdot \frac{4}{\sqrt{3}} = 16\sqrt{3} \approx 27.712813$, whereas the raw printed expression gives $16$ (missing $\sqrt{3}$); for $T_5(3) = K_{2,2,1}$ ($q = 1, r = 2$), $\operatorname{ASO}(T_5(3)) = 4\sqrt{\frac{25}{5}} + 4\cdot\frac{3}{\sqrt{2}} = 4\sqrt{5} + 6\sqrt{2} \approx 17.429553$, whereas the raw printed expression gives $4\sqrt{\frac{25}{3}} + 6\sqrt{2} \approx 20.032287$.

---

## 2. Proof Architecture (Completely Elementary, Zero Calculus)

The proof proceeds in three self-contained stages, using **only elementary algebra, rationalization, and explicit polynomial sum-of-squares (SOS) certificates**—no derivatives, integrals, or analytic approximations—which makes the argument directly valid in any linearly ordered commutative field equipped with nonnegative square roots (formalized as `OrdSqrtField K` in `lean/Proof.lean`).

1. **Stage 1 — Edge-Addition Strict Monotonicity (Theorem 1):**
   Adding any edge $uv \notin E(G)$ with $d_G(u) + d_G(v) \ge 1$ to a graph $G$ without isolated edges strictly increases $\operatorname{ASO}(G)$. Consequently, every non-empty $k$-partite graph $G$ without isolated edges satisfies $\operatorname{ASO}(G) \le \operatorname{ASO}(K_{s_1, \dots, s_k})$ with equality iff $G = K_{s_1, \dots, s_k}$, while the empty graph $E_n$ has $\operatorname{ASO}(E_n) = 0 < \operatorname{ASO}(T_n(k))$.
2. **Stage 2 — Strict Monotonicity Under Part-Size Balancing (Theorem 2):**
   On a complete $k$-partite graph $K_{s_1, \dots, s_k}$ of order $n \ge 3$, whenever two parts satisfy $a = s_p \ge s_q + 2 = b + 2$, moving one vertex from part $p$ to part $q$ strictly increases $\operatorname{ASO}$:
   - If $b = 0$ and $a < n$, $K_s$ is non-empty and the new complete $k$-partite graph is a strict supergraph of $K_s$ (so every added edge has an endpoint of positive degree), hence Stage 1 applies immediately. If $b = 0$ and $a = n$, then $K_s = E_n$ is edgeless (adding a single edge would create an isolated edge, so Stage 1 does not apply to the first edge); instead, a direct comparison gives $\operatorname{ASO}(E_n) = 0 < \operatorname{ASO}(K_{n-1, 1})$.
   - If $b \ge 1$, the exact change decomposes as $\Delta \operatorname{ASO} = \Delta_A - \Delta_B$, where:
     - **Primary pair gain (Lemma 2a):** $\Delta_A > \dfrac{(a - b - 1)\sqrt{n}}{2\sqrt{2}}$.
     - **External-part loss (Lemmas 2b & 2c):** For every nonempty external part of size $c \ge 1$, the telescoping discrete second difference satisfies
       $$R \cdot \bigl((g_n(c, a) - g_n(c, a-1)) - (g_n(c, b+1) - g_n(c, b))\bigr) \le \frac{(a - b - 1)\sqrt{n}}{2\sqrt{2}}, \qquad R = n - a - b,$$
       which sums over all nonempty external parts $i \notin \{p, q\}$ with $s_i \ge 1$ (weighted by $s_i$, with $\sum s_i = R$) to $\Delta_B \le \dfrac{(a - b - 1)\sqrt{n}}{2\sqrt{2}} < \Delta_A$.
3. **Stage 3 — Termination & Exact Formula (Theorem 3):**
   Each balancing step strictly decreases the integer potential $\Phi(s) = \sum_{i=1}^k s_i^2$ by $2(a - b - 1) \ge 2$. By strong induction on $\Phi(s)$, every complete $k$-partite graph reaches a balanced partition (i.e., $T_n(k)$), giving $\operatorname{ASO}(G) \le \operatorname{ASO}(T_n(k))$ with equality iff $G \cong T_n(k)$. Evaluating $\operatorname{ASO}$ on any balanced partition yields the exact closed-form formula.

---

## 3. Stage 1: Edge-Addition Strict Monotonicity

### Lemma 1a (Single-Edge Loss Bound, `h_step_loss_le`)
For all integers $d \ge 1$, $w \ge 1$ with $d + w \ge 3$,

$$h(d, w) - h(d + 1, w) \le \frac{1}{2\sqrt{d}}.$$

**Proof.** Let $A_0 = \frac{d^2 + w^2}{d + w - 2}$ and $A_1 = \frac{(d + 1)^2 + w^2}{d + w - 1}$, so $h(d, w) = \sqrt{A_0}$ and $h(d+1, w) = \sqrt{A_1}$. Their difference satisfies

$$A_0 - A_1 = \frac{N}{(d + w - 2)(d + w - 1)}, \qquad N = (d^2 + w^2)(d + w - 1) - \bigl((d + 1)^2 + w^2\bigr)(d + w - 2).$$

If $N \le 0$, then $\sqrt{A_0} - \sqrt{A_1} \le 0 < \frac{1}{2\sqrt{d}}$. Assume $N > 0$. We verify the exact identity

$$w(d + w - 2) - N = (d - 1)(d + 3w - 2) + 2(w - 2).$$

- If $d = 1$, then $d + w \ge 3 \implies w \ge 2$, so the RHS is $2(w - 2) \ge 0$.
- If $d \ge 2$, then $(d - 1)(d + 3w - 2) + 2(w - 2) \ge 1 \cdot (2 + 3 - 2) + 2(1 - 2) = 1 > 0$.

Hence $N \le w(d + w - 2)$, which yields $A_0 - A_1 \le \frac{w}{d + w - 1}$. Rationalizing:

$$\sqrt{A_0} - \sqrt{A_1} = \frac{A_0 - A_1}{\sqrt{A_0} + \sqrt{A_1}} \le \frac{w}{(d + w - 1)(\sqrt{A_0} + \sqrt{A_1})}.$$

To conclude $\sqrt{A_0} - \sqrt{A_1} \le \frac{1}{2\sqrt{d}}$, it suffices to show $\sqrt{A_0} + \sqrt{A_1} \ge \frac{2w\sqrt{d}}{d + w - 1}$, which follows from $\sqrt{A_0} \ge \frac{w\sqrt{d}}{d + w - 1}$ and $\sqrt{A_1} \ge \frac{w\sqrt{d}}{d + w - 1}$:
- For $A_0$, clearing denominators gives
  $$(d^2 + w^2)(d + w - 1)^2 - d w^2(d + w - 2) = d^2(d + w - 1)^2 + w^2\bigl((w - 1)^2 + d w\bigr) > 0.$$
- For $A_1$, clearing denominators gives
  $$\bigl((d + 1)^2 + w^2\bigr)(d + w - 1) - d w^2 = (d + 1)^2(d + w - 1) + w^2(w - 1) > 0$$
  since $w \ge 1$.

Thus $\sqrt{A_0} + \sqrt{A_1} \ge \frac{2w\sqrt{d}}{d+w-1}$, completing the proof. $\blacksquare$

### Lemma 1b (New-Edge Lower Bound, `h_new_edge_gt`)
For all integers $d_u, d_v \ge 0$ with $d_u + d_v \ge 1$,

$$\frac{\sqrt{d_u + 1} + \sqrt{d_v + 1}}{2} < h(d_u + 1,\, d_v + 1).$$

**Proof.** Let $x = d_u + 1 \ge 1$ and $y = d_v + 1 \ge 1$, so $x + y \ge 3$. By Cauchy–Schwarz, $(\sqrt{x} + \sqrt{y})^2 \le 2(x + y)$, so

$$\left(\frac{\sqrt{x} + \sqrt{y}}{2}\right)^2 \le \frac{x + y}{2}.$$

On the other hand,

$$h(x, y)^2 - \frac{x + y}{2} = \frac{x^2 + y^2}{x + y - 2} - \frac{x + y}{2} = \frac{(x - y)^2 + 2(x + y)}{2(x + y - 2)} > 0.$$

Taking square roots gives $\frac{\sqrt{x} + \sqrt{y}}{2} < h(x, y)$. $\blacksquare$

### Theorem 1 (Edge-Addition Strict Monotonicity, `aso_add_edge_strict` & `aso_lt_completePartite_of_proper_subgraph`)
Let $G$ be a simple graph with no isolated edge, and let $u \ne v$ be non-adjacent vertices with $d_G(u) + d_G(v) \ge 1$. Then $G' = G + uv$ has no isolated edge and $\operatorname{ASO}(G) < \operatorname{ASO}(G')$.

**Proof.** Adding edge $uv$ increases $d(u)$ and $d(v)$ by $1$ and leaves all other degrees unchanged. Thus

$$\operatorname{ASO}(G') - \operatorname{ASO}(G) = h\bigl(d_G(u) + 1,\, d_G(v) + 1\bigr) - \sum_{w \in N_G(u)} \bigl(h(d_G(u), d_G(w)) - h(d_G(u)+1, d_G(w))\bigr) - \sum_{z \in N_G(v)} \bigl(h(d_G(v), d_G(z)) - h(d_G(v)+1, d_G(z))\bigr).$$

By Lemma 1a, if $d_G(u) \ge 1$ then the sum over $N_G(u)$ is bounded above by $d_G(u) \cdot \frac{1}{2\sqrt{d_G(u)}} = \frac{\sqrt{d_G(u)}}{2} \le \frac{\sqrt{d_G(u) + 1}}{2}$ (and trivially $0 \le \frac{\sqrt{1}}{2}$ if $d_G(u) = 0$). Applying the same bound to $v$ and invoking Lemma 1b gives

$$\operatorname{ASO}(G') - \operatorname{ASO}(G) \ge h(d_G(u) + 1, d_G(v) + 1) - \frac{\sqrt{d_G(u) + 1} + \sqrt{d_G(v) + 1}}{2} > 0.$$

**Corollary (Edge Completion).** If $G$ is a proper subgraph of $H = \operatorname{completePartite}(\mathrm{col})$ with no isolated edge and at least one edge $x_0 y_0$, then $\operatorname{ASO}(G) < \operatorname{ASO}(H)$. Indeed, if $u_0 v_0 \in E(H) \setminus E(G)$ has $d_G(u_0) = d_G(v_0) = 0$, then since $\mathrm{col}(x_0) \ne \mathrm{col}(y_0)$ we may replace $u_0 v_0$ by $u_0 x_0$ or $u_0 y_0$ (whichever has distinct endpoints' colors), which is also in $E(H) \setminus E(G)$ and satisfies $d_G(u_0) + d_G(x_0) \ge 1$. Induction on $|E(H) \setminus E(G)|$ completes the corollary. $\blacksquare$

---

## 4. Stage 2: Strict Monotonicity Under Part-Size Balancing

Consider a complete $k$-partite graph $K_{s_1, \dots, s_k}$ of order $n = \sum_{i=1}^k s_i \ge 3$ with two parts $p \ne q$ of sizes $a = s_p$ and $b = s_q$ satisfying $a \ge b + 2$. Let $s'$ be obtained from $s$ by replacing $(a, b)$ with $(a - 1, b + 1)$.

### Case 1: Empty Target Part ($b = 0$)
Moving a vertex $v$ from part $p$ (size $a \ge 2$) into the empty part $q$ preserves all existing edges and adds the $a - 1 \ge 1$ edges between $v$ and the remaining vertices of part $p$.
- If $a = n$, then $K_s = E_n$ is edgeless (so Stage 1 does not apply directly, as adding a single edge creates an isolated edge), and we compare directly: $\operatorname{ASO}(E_n) = 0$, while $K_{s'} = K_{n-1, 1}$ has $n - 1 \ge 2$ edges and no isolated edge (since $n \ge 3$), so $\operatorname{ASO}(K_{s'}) > 0 = \operatorname{ASO}(K_s)$.
- If $2 \le a < n$, then $K_s$ has edges and no isolated edge (in fact $d_{K_s}(v) = n - a \ge 1$), and $K_s \subsetneq K_{s'}$, so every added edge has positive degree sum and $\operatorname{ASO}(K_s) < \operatorname{ASO}(K_{s'})$ by Stage 1.

### Case 2: Positive Target Part ($b \ge 1$)
Set $t = a - b - 1 \ge 1$, $R = n - a - b = \sum_{i \notin \{p, q\},\, s_i \ge 1} s_i \ge 0$, and define for each nonempty external part size $c \ge 1$ the auxiliary function

$$g_n(c, x) = x \cdot h(n - x,\, n - c).$$

Since empty external parts ($s_i = 0$) contribute no edges to either $K_s$ or $K_{s'}$, the exact change in $\operatorname{ASO}$ is

$$\operatorname{ASO}(K_{s'}) - \operatorname{ASO}(K_s) = \Delta_A - \Delta_B,$$

where

$$\Delta_A = (a - 1)(b + 1)\,h(n - a + 1,\, n - b - 1) - a b \, h(n - a,\, n - b),$$

$$\Delta_B = \sum_{\substack{i \notin \{p, q\} \\ s_i \ge 1}} s_i \Bigl[\bigl(g_n(s_i, a) - g_n(s_i, a - 1)\bigr) - \bigl(g_n(s_i, b + 1) - g_n(s_i, b)\bigr)\Bigr].$$

We bound $\Delta_A$ strictly from below and $\Delta_B$ from above by the **exact same threshold** $\dfrac{t\sqrt{n}}{2\sqrt{2}}$.

### Lemma 2a (Primary Pair Gain Lower Bound, `deltaA_gt`)
For all integers $n, a, b$ with $1 \le b$, $b + 2 \le a$, and $a + b \le n$, letting $t = a - b - 1 \ge 1$,

$$\Delta_A > \frac{t\sqrt{n}}{2\sqrt{2}}.$$

**Proof.** Let $P_0 = ab \ge 1$, $P_1 = (a - 1)(b + 1) = P_0 + t$, $S = 2n - a - b$, $D = S - 2 = 2n - a - b - 2 \ge 2$, and

$$Q_1 = (n - a + 1)^2 + (n - b - 1)^2, \qquad Q_0 = (n - a)^2 + (n - b)^2 = Q_1 + 2t.$$

We first record two exact integer identities (verified directly in `deltaA_gt` in `lean/Proof.lean` with no case splits):

$$2Q_1 - 4P_0 = (a - b - 2)^2 + (a - b)^2 + 4n(n - a - b) \ge 0 \implies 2P_0 \le Q_1,$$

$$2Q_1 - S^2 = (a - b - 2)^2 \ge 0 \implies S^2 \le 2Q_1.$$

(Note that at the boundary $a = b + 2$, e.g. $(n, a, b) = (4, 3, 1)$, we have $n - a + 1 = n - b - 1 = 2$, so $(a - b - 2)^2 = 0$ and both identities hold cleanly.)

Now write

$$\Delta_A = \frac{P_1\sqrt{Q_1} - P_0\sqrt{Q_0}}{\sqrt{D}} = \frac{t\sqrt{Q_1} - P_0(\sqrt{Q_0} - \sqrt{Q_1})}{\sqrt{D}}.$$

Because $Q_0 - Q_1 = 2t > 0$ and $P_0 > 0$, we have $\sqrt{Q_0} + \sqrt{Q_1} > 2\sqrt{Q_1}$ strictly, so rationalizing gives

$$P_0(\sqrt{Q_0} - \sqrt{Q_1}) = \frac{2 t P_0}{\sqrt{Q_0} + \sqrt{Q_1}} < \frac{t P_0}{\sqrt{Q_1}} \le \frac{t\sqrt{Q_1}}{2},$$

where the last inequality uses $2P_0 \le Q_1$. Consequently,

$$\Delta_A > \frac{t\sqrt{Q_1}}{2\sqrt{D}}.$$

Finally, since $a + b \le n$ implies $n \le 2n - a - b = S$ and $D = S - 2 < S$, we obtain $n D < S^2 \le 2Q_1$, whence $\sqrt{Q_1 / D} \ge \sqrt{n / 2}$ (in fact strictly greater). Equivalently, $8(Q_1 - P_0)^2 \ge 2Q_1^2 \ge S^2 Q_1 \ge n D Q_1$. Therefore

$$\Delta_A > \frac{t\sqrt{Q_1}}{2\sqrt{D}} \ge \frac{t\sqrt{n}}{2\sqrt{2}}. \qquad \blacksquare$$

### Lemma 2b (Zero-Calculus Discrete Second-Difference Bound, `d2g_bound`)
For all integers $n, c, x$ with $n \ge 5$, $c \ge 1$, $x \ge 2$, $c + x + 2 \le n$, and $n - c \ge 4$, let

$$\Delta^2 g_n(c, x) = g_n(c, x + 1) - 2 g_n(c, x) + g_n(c, x - 1).$$

Then

$$(n - x - 2)\,\Delta^2 g_n(c, x) \le \frac{\sqrt{n}}{2\sqrt{2}}.$$

**Proof.** Set $u = n - x \ge 3$, $v = n - c \ge 4$, $B = u + v - 2$, and $C_v = v^2 + (v - 2)^2$. Note the domain constraints $u + 2 \le n$, $v + 1 \le n$, and $n \le u + v - 2 = B$, which also imply $n \le B \le 2n - 1$.

Write $q(w) = \frac{w^2 + v^2}{w + v - 2}$ and $q_- = q(u - 1)$, $q_0 = q(u)$, $q_+ = q(u + 1)$.

1. **Decomposition of $\Delta^2 g_n(c, x)$:**
   $$\Delta^2 g_n(c, x) = \bigl(\sqrt{q_-} - \sqrt{q_+}\bigr) + x\bigl(\sqrt{q_-} - 2\sqrt{q_0} + \sqrt{q_+}\bigr).$$

2. **Exact Laurent-type expansion of $q(w)$:** Setting $m = w + v - 2$,
   $$q(w) = m - 2(v - 2) + \frac{C_v}{m}.$$
   From this we read off two exact identities:
   - First difference:
     $$q_- - q_+ = \frac{2\bigl(C_v - (B^2 - 1)\bigr)}{B^2 - 1}.$$
   - Second difference:
     $$q_- - 2 q_0 + q_+ = \frac{2 C_v}{B(B^2 - 1)} > 0.$$

3. **Concavity bound on $\sqrt{q_-} - 2\sqrt{q_0} + \sqrt{q_+}$:**
   By AM–GM, $\frac{\sqrt{q_-} + \sqrt{q_+}}{2} \le \sqrt{\frac{q_- + q_+}{2}}$, so
   $$\sqrt{q_-} - 2\sqrt{q_0} + \sqrt{q_+} \le 2\left(\sqrt{\frac{q_- + q_+}{2}} - \sqrt{q_0}\right) = \frac{q_- - 2q_0 + q_+}{\sqrt{(q_- + q_+)/2} + \sqrt{q_0}} \le \frac{q_- - 2q_0 + q_+}{2\sqrt{q_0}}.$$
   Since $q_0 = \frac{u^2 + v^2}{B} > \frac{v^2}{B}$, we have $\sqrt{q_0} > \frac{v}{\sqrt{B}}$, and therefore
   $$\sqrt{q_-} - 2\sqrt{q_0} + \sqrt{q_+} \le \frac{C_v}{(B^2 - 1)\, v \sqrt{B}}.$$

4. **Linear lower bound on $\sqrt{2 n B}$ (`sqrt_two_n_B_ge`):**
   Since $n \le B \le 2n - 1$, we have
   $$64(2nB) - (6n + 5B)^2 = (2n - B)(25B - 18n) \ge 0 \implies \sqrt{2 n B} \ge \frac{6n + 5B}{8}.$$

5. **Case split on $C_v$ vs. $B^2 - 1$:**
   - **Case 1 ($C_v \le B^2 - 1$):** Then $q_- \le q_+$, so $\sqrt{q_-} - \sqrt{q_+} \le 0$ and
     $$(u - 2)\,\Delta^2 g_n(c, x) \le \frac{(u - 2)(n - u) C_v}{(B^2 - 1)\, v \sqrt{B}}.$$
     Using $\sqrt{2nB} \ge \frac{6n + 5B}{8}$, the target bound $\le \frac{\sqrt{n}}{2\sqrt{2}}$ reduces to the polynomial inequality $P_1(n, u, v) \ge 0$, where
     $$P_1(n, u, v) = (B^2 - 1) v (6n + 5B) - 32(u - 2)(n - u) C_v.$$
   - **Case 2 ($C_v > B^2 - 1$):** Then $q_- > q_+$. Using $\sqrt{q_-} > \frac{v}{\sqrt{B - 1}}$, $\sqrt{q_+} > \frac{v}{\sqrt{B + 1}}$, and the convexity inequality $\frac{1}{\sqrt{B - 1}} + \frac{1}{\sqrt{B + 1}} \ge \frac{2}{\sqrt{B}}$ (since squaring gives $\frac{2B}{B^2 - 1} + \frac{2}{\sqrt{B^2 - 1}} > \frac{2B}{B^2} + \frac{2}{B} = \frac{4}{B}$), we get $\sqrt{q_-} + \sqrt{q_+} > \frac{2v}{\sqrt{B}}$, whence
     $$\sqrt{q_-} - \sqrt{q_+} = \frac{q_- - q_+}{\sqrt{q_-} + \sqrt{q_+}} \le \frac{B\bigl(C_v - (B^2 - 1)\bigr)}{(B^2 - 1)\, v \sqrt{B}}.$$
     Adding the second-difference bound and invoking $\sqrt{2nB} \ge \frac{6n + 5B}{8}$ reduces the target inequality to $P_2(n, u, v) \ge 0$, where
     $$P_2(n, u, v) = (B^2 - 1) v (6n + 5B) - 32(u - 2)\Bigl(B\bigl(C_v - (B^2 - 1)\bigr) + (n - u) C_v\Bigr).$$

6. **Affine-in-$n$ SOS certification of $P_1 \ge 0$ and $P_2 \ge 0$ (`polyD1_nonneg`, `polyD2_nonneg`):**
   Notice that **both $P_1(n, u, v)$ and $P_2(n, u, v)$ are affine (degree $1$) in $n$**! Therefore, on the interval $n \in [\max(u + 2, v + 1),\, u + v - 2]$, nonnegativity holds everywhere iff it holds at the three boundary families ($x, y, d \ge 0$):
   - **Endpoint A** ($n = u + v - 2$, $u = x + 3$, $v = y + 4$):
     $$P_1 = 4000 + 3168 y + 1976 x + 962 y^2 + 726 xy + 660 x^2 + 25 y(y - x)^2 + 120 y^3 + 272 x^2 y + 44 x^3 + y^2(3y - 5x)^2 + 2y^2(y - x)^2 + 3 xy^3 + 6 x^2 y^2 + 11 x^3 y \ge 0,$$
     $$P_2 = 4640 + 2976 y + 4344 x + 738 y^2 + 1110 xy + 2868 x^2 + y(10y - 13x)^2 + 13 y^3 + 18 xy^2 + 800 x^2 y + 556 x^3 + 11(y^2 - 3xy - x^2)^2 + 3xy(y - 2x)^2 + 29 x^3 y + 21 x^4 \ge 0.$$
   - **Endpoint B** ($n = v + 1$, $u = x + 3$, $v = x + d + 4$):
     - $P_1(x+d+5, x+3, x+d+4)$ has **all strictly positive monomial coefficients** (constant term $4000$);
     - $P_2(x+d+5, x+3, x+d+4) = 4640 + 2976 d + 7384 x + 738 d^2 + 2586 xd + 5116 x^2 + 113 d^3 + 77 xd^2 + 1060 x^2 d + 1628 x^3 + 10(d^2 - xd - 2x^2)^2 + (d^2 - 3xd - 2x^2)^2 + xd^3 + x^2 d^2 + 120 x^3 d + 148 x^4 \ge 0$.
   - **Endpoint C** ($n = u + 2$, $u = y + d + 3$, $v = y + 4$):
     - Both $P_1(y+d+5, y+d+3, y+4)$ and $P_2(y+d+5, y+d+3, y+4)$ have **all strictly positive monomial coefficients** (constant terms $4000$ and $4640$, respectively).

   This completes the proof of Lemma 2b. $\blacksquare$

### Lemma 2c (Telescoping External-Part Bound, `deltaB_single_le`)
For $1 \le b$, $b + 2 \le a$, $1 \le c \le R = n - a - b$, and $a + b + 1 \le n$,

$$R \cdot \Bigl[\bigl(g_n(c, a) - g_n(c, a - 1)\bigr) - \bigl(g_n(c, b + 1) - g_n(c, b)\bigr)\Bigr] \le \frac{(a - b - 1)\sqrt{n}}{2\sqrt{2}}.$$

**Proof.** Telescoping the first differences across $x = b + 1, b + 2, \dots, a - 1$ ($t = a - b - 1$ terms):

$$\bigl(g_n(c, a) - g_n(c, a - 1)\bigr) - \bigl(g_n(c, b + 1) - g_n(c, b)\bigr) = \sum_{x = b + 1}^{a - 1} \Delta^2 g_n(c, x).$$

For each $x \in [b + 1, a - 1]$, we have $x \ge 2$, $c + x + 2 \le R + (a - 1) + 2 = n - b + 1 \le n$, $n - c \ge a + b \ge 4$, and $R = n - a - b \le n - x - 2$. Hence either $\Delta^2 g_n(c, x) \le 0$ (so $R\,\Delta^2 g_n(c, x) \le 0 < \frac{\sqrt{n}}{2\sqrt{2}}$) or $\Delta^2 g_n(c, x) > 0$, in which case $R\,\Delta^2 g_n(c, x) \le (n - x - 2)\,\Delta^2 g_n(c, x) \le \frac{\sqrt{n}}{2\sqrt{2}}$ by Lemma 2b. Summing over the $t = a - b - 1$ values of $x$ yields the result. $\blacksquare$

### Theorem 2 (Balancing Strict Monotonicity, `partiteASO_balance_lt` & `aso_completePartite_balance_step`)
For every complete $k$-partite graph $K_s$ of order $n \ge 3$ with $s_p \ge s_q + 2$, moving one vertex from part $p$ to part $q$ strictly increases $\operatorname{ASO}$ and strictly decreases $\Phi(s) = \sum_{i=1}^k s_i^2$.

**Proof.** The case $b = s_q = 0$ was settled in Case 1 above. For $b \ge 1$:
- If $R = n - a - b = 0$, then $\Delta_B = 0 < \frac{t\sqrt{n}}{2\sqrt{2}} < \Delta_A$ by Lemma 2a.
- If $R \ge 1$, multiplying Lemma 2c by $s_i / R$ for each nonempty external part $i \notin \{p, q\}$ with $s_i \ge 1$ and summing over those nonempty parts (using $\sum_{i \notin \{p, q\},\, s_i \ge 1} s_i = R$) gives
  $$\Delta_B \le \left(\sum_{\substack{i \notin \{p, q\} \\ s_i \ge 1}} \frac{s_i}{R}\right)\frac{t\sqrt{n}}{2\sqrt{2}} = \frac{t\sqrt{n}}{2\sqrt{2}} < \Delta_A.$$
Finally, $\Phi(s) - \Phi(s') = a^2 + b^2 - (a - 1)^2 - (b + 1)^2 = 2(a - b - 1) \ge 2 > 0$. $\blacksquare$

---

## 5. Stage 3: Synthesis and Exact Closed-Form Formula

Let $G$ be any $k$-partite graph of order $n \ge 3$ ($k \ge 2$) without isolated edges, with proper $k$-coloring $\mathrm{col} : V(G) \to \{1, \dots, k\}$, and let $H = \operatorname{completePartite}(\mathrm{col})$.

1. **Balanced evaluation (`turan_aso_formula`):** If $s$ is balanced ($s_i \le s_j + 1$ for all $i, j$) with $\sum_{i=1}^k s_i = n$, then necessarily $s_i \in \{q, q + 1\}$ for all $i$, with exactly $r = n \bmod k$ parts of size $q + 1$ and $k - r$ parts of size $q$. Grouping edges by the pair of part sizes—$(q + 1, q)$, $(q + 1, q + 1)$, and $(q, q)$—and simplifying $h(d, d) = \sqrt{2d^2 / (2d - 2)} = d / \sqrt{d - 1}$ for $d \ge 2$ yields the exact closed-form formula stated in Section 1. In particular, all $k$-partite Turán graphs of order $n$ share the exact same $\operatorname{ASO}$ value, which is strictly positive since $n \ge 3, k \ge 2$ forces at least two non-empty parts and $d(u) + d(v) \ge n \ge 3$ for every edge.
2. **Reduction to $T_n(k)$ (`xu_das_bera_conjecture_4_1`):**
   - If $G$ has no edges, then $\operatorname{ASO}(G) = 0 < \operatorname{ASO}(T_n(k))$ and $G \not\cong T_n(k)$.
   - Otherwise $G$ has at least one edge, so by Stage 1, $\operatorname{ASO}(G) \le \operatorname{ASO}(H)$ with equality iff $G = H$.
   - By strong induction on $\Phi(s) = \sum_{i=1}^k s_i^2$ using Theorem 2, $\operatorname{ASO}(H) \le \operatorname{ASO}(T_n(k))$ with strict inequality whenever the part sizes of $H$ are unbalanced.
   - Combining these inequalities gives $\operatorname{ASO}(G) \le \operatorname{ASO}(T_n(k))$, with equality if and only if $G = H$ and $H$ has balanced part sizes, i.e., $G \cong T_n(k)$. $\blacksquare$

---

## 6. Lean 4 Formalization Map

All lemmas and theorems above are formally verified in pure Lean 4 (`v4.36.0`, zero external dependencies, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) in [lean/Proof.lean](lean/Proof.lean):

| Mathematical Component | Lean 4 Theorem / Definition |
| :--- | :--- |
| Ordered field with square roots | `ASOTuran.OrdSqrtField` |
| Augmented Sombor index $\operatorname{ASO}(G)$ | `ASOTuran.ASO`, `ASOTuran.ASO_eq_sum_lt` |
| Lemma 1a ($h(d, w) - h(d+1, w) \le \frac{1}{2\sqrt{d}}$) | `ASOTuran.h_step_loss_le` |
| Lemma 1b ($\frac{\sqrt{d_u+1}+\sqrt{d_v+1}}{2} < h(d_u+1, d_v+1)$) | `ASOTuran.h_new_edge_gt` |
| Theorem 1 (edge addition & completion) | `ASOTuran.aso_add_edge_strict`, `ASOTuran.aso_lt_completePartite_of_proper_subgraph` |
| Lemma 2a (primary pair balancing lower bound) | `ASOTuran.deltaA_gt` |
| Polynomial SOS certificates $P_1 \ge 0, P_2 \ge 0$ | `ASOTuran.polyD1_nonneg`, `ASOTuran.polyD2_nonneg` |
| Lemma 2b (zero-calculus $\Delta^2 g$ bound) | `ASOTuran.d2g_bound` |
| Lemma 2c (telescoping single external part) | `ASOTuran.deltaB_single_le` |
| Theorem 2 (complete $k$-partite balancing) | `ASOTuran.partiteASO_balance_lt`, `ASOTuran.aso_completePartite_balance_step` |
| Canonical Turán graph existence | `ASOTuran.turanGraph`, `ASOTuran.turanGraph_isTuran` |
| Exact corrected closed-form formula | `ASOTuran.turanASOFormula`, `ASOTuran.turan_aso_formula` |
| **Main Theorem (Conjecture 4.1)** | `ASOTuran.xu_das_bera_conjecture_4_1`, `ASOTuran.xu_das_bera_conjecture_4_1_explicit` |
