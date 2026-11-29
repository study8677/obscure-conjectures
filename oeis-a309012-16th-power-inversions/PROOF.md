# Complete Proof of Zhi-Wei Sun's Parity Conjecture for 16th-Power Residue Inversions (OEIS A309012)

## 1. Statement of the Theorem

Let $p$ be an odd prime, let $m = (p - 1)/2$, and define the **16th-power residue inversion count**
$$
N_{16}(p) \;=\; \bigl|\bigl\{(i, j) : 1 \le i < j \le m \text{ and } (i^{16} \bmod p) > (j^{16} \bmod p)\bigr\}\bigr|,
$$
where $a \bmod p \in \{0, 1, \dots, p - 1\}$ denotes the least nonnegative residue of $a$ modulo $p$ (ties $i^{16} \equiv j^{16} \pmod p$ are not inversions).
For an odd prime $p$, let
$$
\operatorname{legPosCount}(p) \;=\; \Bigl|\Bigl\{0 < k < \frac{p}{4} : \Bigl(\frac{k}{p}\Bigr) = 1\Bigr\}\Bigr|
$$
denote the number of quadratic residues modulo $p$ in the open interval $(0, p/4)$.

> **Theorem (Zhi-Wei Sun's OEIS A309012 Conjecture, July 6, 2019).**
> For every odd prime $p$:
> 1. If $p \equiv 1 \pmod{16}$, then $N_{16}(p) \equiv 0 \pmod 2$.
> 2. If $p \equiv 9 \pmod{16}$, then $N_{16}(p) \equiv \operatorname{legPosCount}(p) \pmod 2$.
> 3. If $p \equiv 3 \text{ or } 5 \pmod 8$, then $N_{16}(p) \equiv \lfloor (p - 3)/8 \rfloor \pmod 2$.

*(Remark: OEIS A309012 makes no parity conjecture for the remaining residue class $p \equiv 7 \pmod 8$. All three parts above are proved here by completely elementary methods without analytic class number formulas, complex analysis, trigonometric functions, or Gauss sums.)*

### Proof Overview

The proof splits cleanly into $p \equiv 1 \pmod 4$ and $p \equiv 3 \pmod 8$, and is formally verified in standalone pure Lean 4 (zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- **Cases $p \equiv 1 \pmod{16}$, $p \equiv 9 \pmod{16}$, and $p \equiv 5 \pmod 8$** (all $p \equiv 1 \pmod 4$) are unified via a **Master Parity Formula** (`A309012/CaseMod4Eq1.lean:639`): for any even divisor $d \ge 2$ of $m = (p - 1)/2$ whose $2d$-th power fibers coincide with the $16$-th power fibers on $\{1, \dots, m\}$, setting $t = (p - 1)/(2d)$,
  $$
  (-1)^{N_{16}(p)} \;\equiv\; (-1)^{(d/2) \cdot t(t + 1)/2} \cdot (2d)^{(p - 1)/4} \pmod p.
  $$
  This formula is derived by combining the **Half-Range Difference-of-Squares Lemma** and **Intra-Fiber Product Formula** (`A309012/HalfRangeDiff.lean`) with the **Roots-of-Unity Discriminant Formula**. Specializing to $d = 8, 4, 2$ yields all three $p \equiv 1 \pmod 4$ cases, using a self-contained 5-line elementary proof of the quarter-range quadratic-residue sign congruence $2^{(p - 1)/4} \equiv (-1)^{\operatorname{legPosCount}(p)} \pmod p$ for $p \equiv 1 \pmod 8$ (`A309012/CaseMod4Eq1.lean:1538`).
- **Case $p \equiv 3 \pmod 8$** (`A309012/CaseMod8Eq3.lean`) is proved purely algebraically over $\mathbb{Z}[X]$ and $\mathbb{Z}[u]$:
  1. **Permutation parity reduction** factors $i \mapsto i^{16} \bmod p$ as $i \mapsto i^2 \bmod p$ followed by $\sigma^3$ ($\sigma(r) = r^2 \bmod p$ on quadratic residues), conjugating $\sigma$ via a primitive root to $a \mapsto 2a \bmod m$ and reducing the claim to proving $2 \mid N_2(p)$.
  2. **Paley difference set in $\mathbb{Z}[X]/(\Phi_p(X))$** shows $P(X)^2 \equiv p^{2k} \pmod{\Phi_p(X)}$ where $k = (p - 3)/8$ and $P(X) = \prod_{1 \le i < j \le m}(X^{r_j} - X^{r_i})$ ($r_i = i^2 \bmod p$). By Eisenstein irreducibility and primality of $\Phi_p(X)$ in $\mathbb{Z}[X]$ (`A309012/PolyRing.lean`), $P(X) \equiv \varepsilon p^k \pmod{\Phi_p(X)}$ for some $\varepsilon \in \{+1, -1\}$.
  3. **Shift $X = 1 - T$** together with $\prod_{1 \le i < j \le m}(j^2 - i^2) \equiv +1 \pmod p$ (`full_diff_sq_prod_mod8_eq3`) and $T^N$-cancellation modulo $\Psi_p(T) = \Phi_p(1 - T)$ pins down $\varepsilon = (-1)^k$.
  4. **Chebyshev lift $X = Y^2$ and exact integer dyadic bisection** (`A309012/Chebyshev.lean`) show that odd $N_2(p)$ would force $S_p(u) \mid (F(u) + p^k)$ in $\mathbb{Z}[u]$, where $F(u) = (4 - u^2)^L \prod S_{d_{ij}}(u)$ with $1 \le d_{ij} < p$. Exact integer dyadic bisection using the Cassini interlacing identity $S_d^2 - S_{d-1} S_{d+1} = 1$ isolates a dyadic grid point near the largest root of $S_p$ on $[0, 2]$ where $F \ge 0$ while $|S_p G| < 1$, yielding a contradiction.

---

## 2. Half-Range Difference-of-Squares Products (`A309012/HalfRangeDiff.lean`)

Let $p$ be an odd prime, $m = (p - 1)/2$, and $H = \{1, 2, \dots, m\}$. For any integer $x$ with $p \nmid x$, let $\overline{x} \in H$ denote the unique element satisfying $\overline{x} \equiv \pm x \pmod p$ (`halfBar p x`). For any integer $c$ with $p \nmid c$, the map $x \mapsto \overline{cx}$ is a permutation of $H$ (`halfBar_mul_perm`).

### Lemma 2.1 (Half-Range Difference Lemma, `halfRange_lt_parity`)
Let $p$ be an odd prime and $2 \le a \le p - 2$. Define
$$
L(a) \;=\; |\{x \in H : \overline{ax} < x\}|, \qquad
K(a) \;=\; |\{x \in H : x + \overline{ax} > m\}|.
$$
Then $K(a)$ is even (`halfSumGtCount_even`), and
$$
(a^2 - 1)^m \;\equiv\; (-1)^{L(a)} \pmod p.
$$

*Proof.*
Since $2 \le a \le p - 2$, none of $a$, $a + 1$, $a - 1$ is divisible by $p$. For each $x \in H$, set $y = \overline{ax} \in H$, $s = \overline{y + x} \in H$, and $d_x = |y - x| \in H$. Because $y \equiv \varepsilon_x a x \pmod p$ with $\varepsilon_x \in \{+1, -1\}$ (so $\varepsilon_x^2 = 1$), we have
$$
y + x \equiv \varepsilon_x (a + \varepsilon_x) x \pmod p, \qquad
y - x \equiv \varepsilon_x (a - \varepsilon_x) x \pmod p,
$$
and since $\overline{\varepsilon_x u} = \overline{u}$, the unordered pair $\{s, d_x\} = \{\overline{y + x}, \overline{y - x}\}$ equals $\{\overline{(a + 1)x},\, \overline{(a - 1)x}\}$ (`halfBar_sum_diff_pair`).

1. **Evenness of $K(a)$:** Since $1 \le x, y \le m$, we have $2 \le y + x \le p - 1 < p$, so
   $$
   s \;=\; \begin{cases} y + x & \text{if } x + y \le m, \\ p - (y + x) & \text{if } x + y > m. \end{cases}
   $$
   Observe that $(y + x) + |y - x| = 2\max(x, y)$ is always even, whereas $p - (y + x) + |y - x| = p - 2\min(x, y)$ is odd because $p$ is odd. Thus $s + d_x \equiv [x + y > m] \pmod 2$ for every $x \in H$. Summing over $x \in H$ and using that $x \mapsto \overline{(a + 1)x}$ and $x \mapsto \overline{(a - 1)x}$ both permute $H$:
   $$
   K(a) \;\equiv\; \sum_{x \in H} (s + d_x)
   \;=\; \sum_{x \in H} \overline{(a + 1)x} + \sum_{x \in H} \overline{(a - 1)x}
   \;=\; 2 \sum_{x \in H} x \;\equiv\; 0 \pmod 2.
   $$
2. **Product congruence:** For each $x \in H$, $y - x = (-1)^{[y < x]} d_x$ and $y + x \equiv (-1)^{[x + y > m]} s \pmod p$. Since $y^2 \equiv (ax)^2 \pmod p$,
   $$
   (a^2 - 1) x^2 \;\equiv\; y^2 - x^2 \;=\; (y - x)(y + x)
   \;\equiv\; (-1)^{[y < x] + [x + y > m]} \cdot \overline{(a + 1)x}\,\overline{(a - 1)x} \pmod p.
   $$
   Multiplying over all $x \in H$: the left-hand side is $(a^2 - 1)^m (m!)^2$, while the right-hand side is
   $$
   (-1)^{L(a)} (-1)^{K(a)} \Bigl(\prod_{x \in H} \overline{(a + 1)x}\Bigr)\Bigl(\prod_{x \in H} \overline{(a - 1)x}\Bigr)
   \;=\; (-1)^{L(a)} (m!)^2,
   $$
   because $K(a)$ is even and both maps permute $H$. Canceling $(m!)^2 \not\equiv 0 \pmod p$ gives $(a^2 - 1)^m \equiv (-1)^{L(a)} \pmod p$. $\square$

### Theorem 2.2 (Intra-Fiber Difference-of-Squares Product, `sameFiberPairs_prod_general`)
Let $p$ be an odd prime and $d \ge 1$ a divisor of $m = (p - 1)/2$. Let
$$
\mathcal{F}_d \;=\; \bigl\{(i, j) : 1 \le i < j \le m \text{ and } i^{2d} \equiv j^{2d} \pmod p\bigr\}.
$$
Then:
- If $d$ is even (which forces $p \equiv 1 \pmod 4$),
  $$
  \prod_{(i, j) \in \mathcal{F}_d} (j^2 - i^2) \;\equiv\; (-1)^{d/2 - 1 + (p - 1)/4} \cdot m! \pmod p.
  $$
- If $d$ is odd,
  $$
  \prod_{(i, j) \in \mathcal{F}_d} (j^2 - i^2) \;\equiv\; \bigl((m!)^2\bigr)^{(d - 1)/2} \pmod p.
  $$

*Proof.*
Since $2d \mid (p - 1)$, choose an element $z \in \{1, \dots, p - 1\}$ of exact multiplicative order $2d$ modulo $p$ (`exists_order_of_dvd`), so $z^d \equiv -1 \pmod p$. For each $1 \le k \le d - 1$, let $a_k = z^k \bmod p \in \{2, \dots, p - 2\}$. Two elements $i < j$ in $H$ satisfy $i^{2d} \equiv j^{2d} \pmod p$ if and only if $j \equiv \pm a_k i \pmod p$ (i.e., $j = \overline{a_k i}$) for a unique $k \in \{1, \dots, d - 1\}$. Because $a_{d - k} \equiv -a_k^{-1} \pmod p$, we have $\overline{a_{d - k} y} = x \iff \overline{a_k x} = y$. Thus the pairs in $\mathcal{F}_d$ partition into disjoint ratio classes indexed by $\{k, d - k\}$ for $1 \le k \le \lfloor d/2 \rfloor$:

1. **Non-involution ratio class $\{k, d - k\}$ ($1 \le k < d/2$, `non_invol_ratio_class_prod`):**
   Here $a_k^2 \not\equiv -1 \pmod p$, so $k \neq d - k$ and the map $x \mapsto \bigl(\min(x, \overline{a_k x}),\, \max(x, \overline{a_k x})\bigr)$ is a bijection from $H$ onto the ratio class $\{k, d - k\}$! (Each pair $(i, j)$ in the class appears once with $x = i, \overline{a_k i} = j$, OR once with $x = j, \overline{a_k j} = i$, and never both since $a_k^2 \not\equiv \pm 1 \pmod p$.)
   For each $x \in H$ with $y = \overline{a_k x}$, we have
   $$
   \max(x, y)^2 - \min(x, y)^2 \;=\; (-1)^{[y < x]} (y^2 - x^2) \;\equiv\; (-1)^{[y < x]} (a_k^2 - 1) x^2 \pmod p.
   $$
   Multiplying over all $x \in H$ and applying Lemma 2.1 yields the exact contribution of each non-involution class:
   $$
   \prod_{\{k, d - k\}} (j^2 - i^2)
   \;\equiv\; (-1)^{L(a_k)} (a_k^2 - 1)^m (m!)^2
   \;\equiv\; (-1)^{2 L(a_k)} (m!)^2 \;=\; (m!)^2 \pmod p.
   $$
   When $p \equiv 1 \pmod 4$, $(m!)^2 \equiv -1 \pmod p$ by Wilson's theorem (`half_fact_sq_mod4_eq1`), so each non-involution class contributes $-1$. There are $\lfloor (d - 1)/2 \rfloor$ such classes ($d/2 - 1$ when $d$ is even; $(d - 1)/2$ when $d$ is odd).

2. **Involution ratio class $k = d/2$ (present iff $d$ is even, `invol_ratio_class_prod`):**
   Here $a = a_{d/2}$ satisfies $a^2 \equiv -1 \pmod p$, so $f(x) = \overline{ax}$ is a fixed-point-free involution on $H$. Let $S = \{x \in H : x < f(x)\}$; then $H = S \sqcup f(S)$ and the involution ratio class consists precisely of the pairs $(x, f(x))$ for $x \in S$.
   For each $x \in S$ with $y = f(x)$, write $y \equiv \varepsilon_x a x \pmod p$ ($\varepsilon_x \in \{\pm 1\}$). Using $a^2 \equiv -1 \pmod p$:
   - if $\varepsilon_x = +1$, then $y - x \equiv (a - 1) x \pmod p$ and $(a - 1)y \equiv (a^2 - a)x \equiv -(x + y) \pmod p$;
   - if $\varepsilon_x = -1$, then $y + x \equiv -(a - 1) x \pmod p$ and $(a - 1)y \equiv (-a^2 + a)x \equiv -(y - x) \pmod p$.
   In both cases, the unordered pair $\{y - x,\, \overline{y + x}\}$ equals $\{\overline{(a - 1)x},\, \overline{(a - 1)y}\}$.
   Set $K_2 = |\{x \in S : x + f(x) > m\}|$. As in Lemma 2.1, $(y - x) + \overline{y + x} \equiv [x + y > m] \pmod 2$. Summing over $x \in S$ (using $H = S \sqcup f(S)$ and writing $q = (p - 1)/4$, so $m = 2q$):
   $$
   K_2 \;\equiv\; \sum_{x \in S} \bigl(\overline{(a - 1)x} + \overline{(a - 1)f(x)}\bigr)
   \;=\; \sum_{z \in H} \overline{(a - 1)z}
   \;=\; \sum_{z = 1}^{2q} z
   \;=\; q(2q + 1) \;\equiv\; q \;=\; \frac{p - 1}{4} \pmod 2.
   $$
   Multiplying $f(x)^2 - x^2 = (f(x) - x)(f(x) + x) \equiv (-1)^{[x + f(x) > m]} \overline{(a - 1)x}\,\overline{(a - 1)f(x)} \pmod p$ over all $x \in S$ gives the exact contribution of the involution class:
   $$
   \prod_{x \in S} \bigl(f(x)^2 - x^2\bigr)
   \;\equiv\; (-1)^{K_2} \prod_{z \in H} \overline{(a - 1)z}
   \;=\; (-1)^{(p - 1)/4} \cdot m! \pmod p.
   $$

Multiplying all ratio classes together yields both formulas of Theorem 2.2. $\square$

### Corollaries of Theorem 2.2
- **Corollary 2.3 (`intra_fiber_prod_mod4_eq1`):** For $p \equiv 1 \pmod 4$ and any even divisor $d \ge 2$ of $m$,
  $$
  \prod_{(i, j) \in \mathcal{F}_d} (j^2 - i^2) \;\equiv\; (-1)^{d/2 - 1 + (p - 1)/4} \cdot m! \pmod p.
  $$
- **Corollary 2.4 (`full_diff_sq_prod_mod4_eq1`):** Taking $d = m$ when $p \equiv 1 \pmod 4$ (so $\mathcal{F}_m$ is the set of all pairs $1 \le i < j \le m$, and $m/2 - 1 + (p - 1)/4 = 2((p - 1)/4 - 1) + 1$ is odd),
  $$
  \prod_{1 \le i < j \le m} (j^2 - i^2) \;\equiv\; -m! \pmod p.
  $$
- **Corollary 2.5 (`full_diff_sq_prod_mod8_eq3`):** Taking $d = m = 4k + 1$ (odd!) when $p \equiv 3 \pmod 8$, Wilson's theorem gives $(-1)^m (m!)^2 \equiv (p - 1)! \equiv -1 \pmod p$, hence $(m!)^2 \equiv +1 \pmod p$, so
  $$
  \prod_{1 \le i < j \le m} (j^2 - i^2) \;\equiv\; \bigl((m!)^2\bigr)^{2k} \;\equiv\; +1 \pmod p.
  $$

---

## 3. Unified Proof for $p \equiv 1 \pmod 4$: Cases $1 \pmod{16}$, $9 \pmod{16}$, and $5 \pmod 8$ (`A309012/CaseMod4Eq1.lean`)

### Lemma 3.1 (Discriminant of $t$-th Roots of Unity, `disc_roots_of_unity`)
Let $p$ be an odd prime, let $t \ge 1$ divide $p - 1$, and let $W = \{w_1, \dots, w_t\} \subset \{1, \dots, p - 1\}$ be the $t$ distinct $t$-th roots of unity modulo $p$. Then
$$
\prod_{1 \le r < s \le t} (w_s - w_r)^2 \;\equiv\; (-1)^{t(t + 1)/2 - 1} \cdot t^t \pmod p.
$$

*Proof.*
Since $X^t - 1 \equiv \prod_{s=1}^t (X - w_s) \pmod p$ (`poly_prod_linear_cong`), dividing by $X - w_r$ gives $\prod_{s \neq r} (X - w_s) \equiv \sum_{j=0}^{t-1} w_r^{t - 1 - j} X^j \pmod p$. Evaluating at $X = w_r$ yields $\prod_{s \neq r} (w_r - w_s) \equiv t w_r^{t - 1} \pmod p$. Multiplying over all $r = 1, \dots, t$:
- The left-hand side is $\prod_{r \neq s} (w_r - w_s) = (-1)^{t(t - 1)/2} \prod_{1 \le r < s \le t} (w_s - w_r)^2$.
- Since $\prod_{r=1}^t (-w_r) \equiv -1 \pmod p$ (evaluating $X^t - 1 = \prod(X - w_r)$ at $X = 0$), we have $\prod_{r=1}^t w_r \equiv (-1)^{t - 1} \pmod p$, and because $w_r^t \equiv 1 \pmod p$, $\prod_{r=1}^t w_r^{t - 1} \equiv (\prod w_r)^{-1} \equiv (-1)^{t - 1} \pmod p$.
Thus $(-1)^{t(t - 1)/2} \prod_{r < s} (w_s - w_r)^2 \equiv (-1)^{t - 1} t^t \pmod p$. Multiplying by $(-1)^{t(t - 1)/2}$ and noting $t(t - 1)/2 + (t - 1) = t(t + 1)/2 - 1$ gives the claim. $\square$

### Theorem 3.2 (Master Parity Congruence for $p \equiv 1 \pmod 4$, `master_parity_mod4_eq1`)
Let $p$ be a prime with $p \equiv 1 \pmod 4$, let $m = (p - 1)/2$, and let $d \ge 2$ be an **even** divisor of $m$. Set $t = m / d = (p - 1)/(2d) \ge 1$. Assume that for all $i, j \in H = \{1, \dots, m\}$,
$$
i^{16} \equiv j^{16} \pmod p \;\Longleftrightarrow\; i^{2d} \equiv j^{2d} \pmod p.
$$
Then
$$
(-1)^{N_{16}(p)} \;\equiv\; (-1)^{(d/2) \cdot t(t + 1)/2} \cdot (2d)^{(p - 1)/4} \pmod p.
$$

*Proof.*
Let $g$ be a primitive root modulo $p$ (`exists_primitive_root`), and let $W = \{g^{2dk} \bmod p : 0 \le k < t\} \subset \{1, \dots, p - 1\}$ be the set of $t$ distinct $t$-th roots of unity modulo $p$. For every $x \in H$, $(x^{2d})^t = x^{p - 1} \equiv 1 \pmod p$, so $x^{2d} \bmod p \in W$. Thus $H$ partitions into $t$ disjoint fibers
$$
F_w \;=\; \{x \in H : x^{2d} \equiv w \pmod p\} \qquad (w \in W).
$$
For each $w \in W$, the squares $\{x^2 \bmod p : x \in F_w\}$ are pairwise distinct (since $x_1^2 \equiv x_2^2$ on $H$ implies $x_1 = x_2$) and are roots of $X^d - w \equiv 0 \pmod p$. Since $w = g^{2dk}$ has $d$ distinct $d$-th roots $\{g^{2k + 2tr} \bmod p : 0 \le r < d\}$ in $\mathbb{F}_p^\times$, each of which is a quadratic residue and hence equals $x^2 \bmod p$ for a unique $x \in H$, we have $|F_w| = d$ and the polynomial factorization
$$
\prod_{x \in F_w} (X - x^2) \;\equiv\; X^d - w \pmod p \qquad \text{for every } w \in W.
$$

By the fiber-equivalence hypothesis, the residue $x^{16} \bmod p$ is constant on each fiber $F_w$ — denote its common value by $v(w) \in \{1, \dots, p - 1\}$ — and $v(w_1) \neq v(w_2)$ whenever $w_1 \neq w_2 \in W$.

Now partition all ordered pairs $\mathcal{P} = \{(i, j) : 1 \le i < j \le m\}$ into:
- **intra-fiber pairs** $\mathcal{F}_d = \{(i, j) \in \mathcal{P} : i^{2d} \equiv j^{2d} \pmod p\}$ (which have $i^{16} \equiv j^{16} \pmod p$, contributing **zero** inversions), and
- **cross-fiber pairs** $\mathcal{C}_d = \{(i, j) \in \mathcal{P} : i^{2d} \not\equiv j^{2d} \pmod p\}$.

For each $(i, j) \in \mathcal{C}_d$, define the **directed difference of squares**
$$
\operatorname{dirVal}(i, j) \;=\; \begin{cases}
j^2 - i^2 & \text{if } (i^{16} \bmod p) < (j^{16} \bmod p), \\
i^2 - j^2 & \text{if } (i^{16} \bmod p) > (j^{16} \bmod p).
\end{cases}
$$
Since every inversion of $i \mapsto i^{16} \bmod p$ on $H$ lies in $\mathcal{C}_d$, we have
$$
\prod_{(i, j) \in \mathcal{C}_d} (j^2 - i^2) \;=\; (-1)^{N_{16}(p)} \prod_{(i, j) \in \mathcal{C}_d} \operatorname{dirVal}(i, j).
$$
Next, group $\mathcal{C}_d$ by unordered pairs $\{w_1, w_2\} \subset W$. For each unordered pair $\{w_1, w_2\}$, order it as $(a, b)$ so that $v(a) < v(b)$. Then the cross-fiber pairs between $F_a$ and $F_b$ are precisely $\{(\min(x, y), \max(x, y)) : x \in F_a, y \in F_b\}$, and for every $x \in F_a$, $y \in F_b$:
- if $x < y$, then $x^{16} \bmod p = v(a) < v(b) = y^{16} \bmod p$, so $\operatorname{dirVal}(x, y) = y^2 - x^2$;
- if $y < x$, then $y^{16} \bmod p = v(b) > v(a) = x^{16} \bmod p$, so $\operatorname{dirVal}(y, x) = y^2 - x^2$.
In both cases $\operatorname{dirVal}(\min(x, y), \max(x, y)) = y^2 - x^2$! Using the fiber polynomial identity $\prod_{x \in F_a}(X - x^2) \equiv X^d - a \pmod p$ at $X = y^2$ (where $(y^2)^d = y^{2d} \equiv b \pmod p$ for $y \in F_b$):
$$
\prod_{x \in F_a} \prod_{y \in F_b} \operatorname{dirVal}(\min(x, y), \max(x, y))
\;=\; \prod_{y \in F_b} \prod_{x \in F_a} (y^2 - x^2)
\;\equiv\; \prod_{y \in F_b} \bigl((y^2)^d - a\bigr)
\;\equiv\; \prod_{y \in F_b} (b - a)
\;=\; (b - a)^d \pmod p.
$$
Because **$d$ is even**, $(b - a)^d = (w_2 - w_1)^d$ regardless of which of $w_1, w_2$ is $a$ or $b$. Multiplying over all $\binom{t}{2}$ unordered pairs in $W$ and applying Lemma 3.1 (noting $t \cdot (d/2) = m/2 = (p - 1)/4$):
$$
\prod_{(i, j) \in \mathcal{C}_d} \operatorname{dirVal}(i, j)
\;\equiv\; \Bigl(\prod_{1 \le r < s \le t} (w_s - w_r)^2\Bigr)^{d/2}
\;\equiv\; (-1)^{(d/2)(t(t + 1)/2 - 1)} \cdot t^{(p - 1)/4} \pmod p.
$$

Finally, combine $\prod_{\mathcal{P}}(j^2 - i^2) = \bigl(\prod_{\mathcal{F}_d}(j^2 - i^2)\bigr)\bigl(\prod_{\mathcal{C}_d}(j^2 - i^2)\bigr)$ with Corollaries 2.3 and 2.4:
$$
-m! \;\equiv\; \Bigl((-1)^{d/2 - 1 + (p - 1)/4}\, m!\Bigr) \cdot \Bigl((-1)^{N_{16}(p)} (-1)^{(d/2)(t(t + 1)/2 - 1)}\, t^{(p - 1)/4}\Bigr) \pmod p.
$$
Multiply both sides by $(2d)^{(p - 1)/4}$. Since $(2d) t = p - 1 \equiv -1 \pmod p$, we have $((2d) t)^{(p - 1)/4} \equiv (-1)^{(p - 1)/4} \pmod p$. Canceling $m! \not\equiv 0 \pmod p$ gives
$$
-(2d)^{(p - 1)/4} \;\equiv\; (-1)^{s_1 + s_2 + N_{16}(p) + (p - 1)/4} \pmod p,
$$
where $s_1 = d/2 - 1 + (p - 1)/4$ and $s_2 = (d/2)(t(t + 1)/2 - 1)$. Negating both sides adds $1$ to the exponent of $-1$:
$$
s_1 + s_2 + N_{16}(p) + \frac{p - 1}{4} + 1
\;=\; 2 \cdot \frac{p - 1}{4} + \frac{d}{2} \cdot \frac{t(t + 1)}{2} + N_{16}(p)
\;\equiv\; \frac{d}{2} \cdot \frac{t(t + 1)}{2} + N_{16}(p) \pmod 2.
$$
Thus $(2d)^{(p - 1)/4} \equiv (-1)^{(d/2) \cdot t(t + 1)/2 + N_{16}(p)} \pmod p$. Multiplying both sides by $(-1)^{(d/2) \cdot t(t + 1)/2}$ completes the proof:
$$
(-1)^{N_{16}(p)} \;\equiv\; (-1)^{(d/2) \cdot t(t + 1)/2} \cdot (2d)^{(p - 1)/4} \pmod p. \qquad \square
$$

### Lemma 3.3 (Quarter-Range Quadratic-Residue Sign Congruence for $p \equiv 1 \pmod 8$, `two_pow_quarter_mod8_eq1`)
For every prime $p \equiv 1 \pmod 8$,
$$
2^{(p - 1)/4} \;\equiv\; (-1)^{\operatorname{legPosCount}(p)} \pmod p.
$$
*(Proved directly below by an elementary 5-line permutation argument with no external references.)*

*Proof.*
Let $Q = \{x \in H : (x/p) = 1\}$ be the set of quadratic residues in $H = \{1, \dots, (p - 1)/2\}$.
1. Since $p \equiv 1 \pmod 4$, $-1$ is a quadratic residue modulo $p$ (as $(m!)^2 \equiv -1 \pmod p$), so $x$ is a QR if and only if $p - x$ is a QR. Because $\{1, \dots, p - 1\}$ contains $(p - 1)/2$ quadratic residues in total, $|Q| = (p - 1)/4$, which is **even** because $p \equiv 1 \pmod 8$.
2. Since $p \equiv 1 \pmod 8$, $2$ is a quadratic residue modulo $p$ (`two_legendre_mod8_eq1`), so for every $x \in Q$, $2x$ is a QR and hence $\overline{2x} \in \{2x, p - 2x\}$ is also in $Q$. Because $x \mapsto \overline{2x}$ is injective on $H$, it restricts to a permutation of $Q$.
3. Partition $Q = Q_1 \sqcup Q_2$ where $Q_1 = \{x \in Q : x \le (p - 1)/4\}$ (so $|Q_1| = \operatorname{legPosCount}(p)$) and $Q_2 = \{x \in Q : x > (p - 1)/4\}$. For each $x \in Q$:
   - if $x \in Q_1$, then $2x \le (p - 1)/2$, so $\overline{2x} = 2x$;
   - if $x \in Q_2$, then $(p - 1)/2 < 2x < p$, so $\overline{2x} = p - 2x \equiv -2x \pmod p$.
4. Multiplying over all $x \in Q$ gives
   $$
   \prod_{x \in Q} x \;=\; \prod_{x \in Q} \overline{2x}
   \;\equiv\; (-1)^{|Q_2|} \cdot 2^{|Q|} \prod_{x \in Q} x \pmod p.
   $$
   Canceling $\prod_{x \in Q} x \not\equiv 0 \pmod p$ yields $1 \equiv (-1)^{|Q_2|} 2^{(p - 1)/4} \pmod p$, i.e., $2^{(p - 1)/4} \equiv (-1)^{|Q_2|} \pmod p$.
5. Finally, $|Q_1| + |Q_2| = |Q| = (p - 1)/4$ is **even**, so $|Q_2| \equiv |Q_1| = \operatorname{legPosCount}(p) \pmod 2$. Hence $2^{(p - 1)/4} \equiv (-1)^{\operatorname{legPosCount}(p)} \pmod p$. $\square$

### Specializations of Theorem 3.2

- **Part 1: $p \equiv 1 \pmod{16}$ (`a309012_mod16_eq1`).**
  Apply Theorem 3.2 with $d = 8$ (so $2d = 16$, and the fiber-equivalence hypothesis is an identity). Since $d/2 = 4$ is even, $(-1)^{4 \cdot t(t + 1)/2} = 1$, and by Fermat's Little Theorem,
  $$
  (2 \cdot 8)^{(p - 1)/4} \;=\; 2^{4 \cdot (p - 1)/4} \;=\; 2^{p - 1} \;\equiv\; 1 \pmod p.
  $$
  Hence $(-1)^{N_{16}(p)} \equiv 1 \pmod p$, so $N_{16}(p) \equiv 0 \pmod 2$.

- **Part 2: $p \equiv 9 \pmod{16}$ (`a309012_mod16_eq9`).**
  Apply Theorem 3.2 with $d = 4$, so $2d = 8$ and $t = (p - 1)/8$ is odd. Writing $p - 1 = 8t = 16 \lfloor t/2 \rfloor + 8$, for $i, j \in H$ we have $i^8 \equiv j^8 \implies i^{16} \equiv j^{16}$, and conversely $i^{16} \equiv j^{16}$ together with $i^{p - 1} \equiv 1 \equiv j^{p - 1} \pmod p$ gives $i^8 \equiv j^8 \pmod p$ after canceling $i^{16\lfloor t/2\rfloor} \equiv j^{16\lfloor t/2\rfloor}$. Thus the fiber-equivalence hypothesis holds. Since $d/2 = 2$ is even, $(-1)^{2 \cdot t(t + 1)/2} = 1$, and using $(2/p) = 1$ (`two_legendre_mod8_eq1`) together with Lemma 3.3:
  $$
  (2 \cdot 4)^{(p - 1)/4} \;=\; 2^{3(p - 1)/4} \;=\; 2^{(p - 1)/2} \cdot 2^{(p - 1)/4}
  \;\equiv\; 1 \cdot (-1)^{\operatorname{legPosCount}(p)} \pmod p.
  $$
  Hence $(-1)^{N_{16}(p)} \equiv (-1)^{\operatorname{legPosCount}(p)} \pmod p$, so $N_{16}(p) \equiv \operatorname{legPosCount}(p) \pmod 2$.

- **Part 3a: $p \equiv 5 \pmod 8$ (`a309012_mod8_eq5`).**
  Apply Theorem 3.2 with $d = 2$, so $2d = 4$ and $t = (p - 1)/4 = 2k + 1$ where $k = \lfloor (p - 3)/8 \rfloor = (p - 5)/8$. Since $t$ is odd, either $t \equiv 1 \pmod 4$ (so $p - 1 = 4t = 16 \lfloor t/4 \rfloor + 4$) or $t \equiv 3 \pmod 4$ (so $16(\lfloor t/4 \rfloor + 1) = 4t + 4 = (p - 1) + 4$); in either case Fermat's Little Theorem gives $i^{16} \equiv j^{16} \iff i^4 \equiv j^4 \pmod p$ on $H$. Here $d/2 = 1$, $t(t + 1)/2 = (2k + 1)(k + 1)$, and by quadratic reciprocity for $2$ (`two_legendre_mod8_eq5`),
  $$
  (2 \cdot 2)^{(p - 1)/4} \;=\; 2^{(p - 1)/2} \;\equiv\; -1 \pmod p.
  $$
  Because $(2k + 1)(k + 1) + 1 = 2(k(k + 1) + 1) + k \equiv k \pmod 2$, Theorem 3.2 yields
  $$
  (-1)^{N_{16}(p)} \;\equiv\; (-1)^{(2k + 1)(k + 1)} \cdot (-1) \;=\; (-1)^k \pmod p,
  $$
  whence $N_{16}(p) \equiv k = \lfloor (p - 3)/8 \rfloor \pmod 2$.

---

## 4. Elementary Proof for $p \equiv 3 \pmod 8$ (`PolyRing.lean`, `Chebyshev.lean`, `CaseMod8Eq3.lean`)

When $p = 3$, $H = \{1\}$ has no pairs, so $N_{16}(3) = 0 = \lfloor (3 - 3)/8 \rfloor$.
Now assume $p$ is a prime with $p \equiv 3 \pmod 8$ and $p \ge 11$. Write
$$
p = 8k + 3 \quad (k = (p - 3)/8 \ge 1), \qquad m = \frac{p - 1}{2} = 4k + 1.
$$
Let $R = \{i^2 \bmod p : 1 \le i \le m\} \subset \{1, \dots, p - 1\}$ be the set of quadratic residues modulo $p$. Since $p \equiv 3 \pmod 4$, $-1$ is a quadratic non-residue (`neg_not_mem_qrList`), so $R$ and $p - R$ partition $\{1, \dots, p - 1\}$ (`qrList_or_neg_mem`).

### Step 1: Permutation Parity Reduction to $N_2(p)$ (`n16_mod2_eq_n2_add_k`)
Since $p \equiv 3 \pmod 4$, squaring $\sigma(r) = r^2 \bmod p$ is a bijection on $R$ (if $r^2 \equiv s^2$ with $r, s \in R$, then $r + s = p$ is impossible since $p - r \notin R$). The map $i \mapsto i^{16} \bmod p$ on $H$ factors as
$$
i \;\longmapsto\; f(i) = i^2 \bmod p \;\longmapsto\; \sigma(\sigma(\sigma(f(i)))).
$$
For any injection $f$ and bijection $\sigma$, the inversion indicator of $\sigma \circ f$ on each pair $(i, j)$ ($i < j$) equals the pointwise XOR of the inversion indicator of $f$ on $(i, j)$ and the symmetric (unordered) inversion indicator of $\sigma$ on $\{f(i), f(j)\}$ (`invCountFn_comp_parity`). Applying this three times yields
$$
N_{16}(p) \;\equiv\; N_2(p) + 3 \cdot \operatorname{inv}_{\mathrm{unord}}(R, \sigma) \;\equiv\; N_2(p) + \operatorname{inv}_{\mathrm{unord}}(R, \sigma) \pmod 2.
$$
Let $g$ be a primitive root modulo $p$, and set $w = g^2 \bmod p$. Then $h(a) = w^a \bmod p$ is a bijection from $\{0, 1, \dots, m - 1\}$ onto $R$ conjugating $\tau(a) = 2a \bmod m$ to $\sigma$: $h(\tau(a)) = \sigma(h(a))$. By conjugation invariance of permutation parity (`invUnord_conj_parity`), $\operatorname{inv}_{\mathrm{unord}}(R, \sigma) \equiv \operatorname{inv}(\tau) \pmod 2$.

Writing $m = 2q + 1$ ($q = 2k$), direct counting (`invCountFn_dbl_mod_odd`) shows that for each $i \in \{0, \dots, q\}$, the indices $j > i$ with $(2i \bmod m) > (2j \bmod m)$ are precisely $q + 1 \le j \le q + i$ (exactly $i$ values), while for $i > q$ there are none. Hence
$$
\operatorname{inv}(\tau) \;=\; \sum_{i=0}^{2k} i \;=\; \frac{2k(2k + 1)}{2} \;=\; k(2k + 1) \;\equiv\; k \;=\; \frac{p - 3}{8} \pmod 2,
$$
and therefore
$$
N_{16}(p) \;\equiv\; N_2(p) + \frac{p - 3}{8} \pmod 2.
$$
It remains to prove that **$N_2(p)$ is even** (`n2_even_mod8_eq3`, `A309012/CaseMod8Eq3.lean:2558`).

### Step 2: Paley Difference Set and $P(X)^2 \equiv p^{2k} \pmod{\Phi_p(X)}$ (`polyP_sq_mod_phiP`)
Let $\Phi_p(X) = 1 + X + \dots + X^{p-1} \in \mathbb{Z}[X]$ be the $p$-th cyclotomic polynomial. Shifting $X = 1 - T$ gives
$$
\Psi_p(T) \;=\; \Phi_p(1 - T) \;=\; \sum_{j=0}^{p-1} (-1)^j \binom{p}{j + 1} T^j,
$$
which is monic (since $(-1)^{p-1} = 1$) and satisfies Eisenstein's criterion at $p$ (as $p \mid \binom{p}{j+1}$ for $0 \le j < p - 1$ and $p^2 \nmid \binom{p}{1} = p$), hence is irreducible in $\mathbb{Z}[T]$ (`psiP_irred`). Since $X \mapsto 1 - T$ is a ring involution on $\mathbb{Z}[X]$, $\Phi_p(X)$ is irreducible (`phiP_irred`). Combining pseudo-division (`pseudo_div`) with Gauss's Lemma (`gauss_lemma_poly`, `primitive_cancel_const`) proves that **$\Phi_p(X)$ is prime in $\mathbb{Z}[X]$** (`phiP_prime`): $\Phi_p \mid AB \implies \Phi_p \mid A \text{ or } \Phi_p \mid B$.

Define
$$
P(X) \;=\; \prod_{1 \le i < j \le m} \bigl(X^{r_j} - X^{r_i}\bigr) \;\in\; \mathbb{Z}[X], \qquad r_i = i^2 \bmod p.
$$
We establish three facts:
1. **$p \mid \sum_{r \in R} r$** (`sum_qrList_dvd_p`): Since $p \ge 11$, $4 = 2^2 \in R$, so $r \mapsto 4r \bmod p$ permutes $R$. Hence $\sum_{r \in R} r \equiv 4 \sum_{r \in R} r \pmod p$, so $3 \sum_{r \in R} r \equiv 0 \pmod p$ and $p \mid \sum_{r \in R} r$.
2. **Paley difference set** (`paleyCount_eq`): For $d \in \{1, \dots, p - 1\}$, let $c(d) = |\{r \in R : (r + d) \bmod p \in R\}|$. Multiplication by $c \in R$ gives $c(cd \bmod p) = c(d)$, and the bijection $r \mapsto (r + d) \bmod p$ gives $c(p - d) = c(d)$. Since $R \cup (p - R) = \{1, \dots, p - 1\}$, $c(d) = c(1)$ for all $1 \le d \le p - 1$. Double-counting ordered distinct pairs $(r, s) \in R^2$ ($r \neq s$) yields $(p - 1) c(1) = m(m - 1) = (4k + 1)(4k)$, so
   $$
   c(d) \;=\; 2k \qquad \text{for all } 1 \le d \le p - 1.
   $$
3. **Cyclotomic norm identity** (`prod_one_sub_x_pow_mod_phiP`):
   - **Order $p$ of $X$ modulo $\Phi_p(X)$:** From $(X - 1)\Phi_p(X) = X^p - 1$ (`phiP_mul_x_sub_one`), we have $X^p \equiv 1 \pmod{\Phi_p(X)}$. On the other hand, for every $1 \le d < p$, $\Phi_p(X) \nmid (X^d - 1)$ (`not_phiP_dvd_x_pow_sub_one`): when $d < p - 1 = \deg \Phi_p$, this is immediate by degree comparison; when $d = p - 1$, both $X^{p-1} - 1$ and $\Phi_p(X)$ are monic of degree $p - 1$, so $\Phi_p \mid (X^{p-1} - 1)$ would force $X^{p-1} - 1 = \Phi_p(X)$, contradicting constant terms $-1 \neq 1$. Likewise $\Phi_p(X) \nmid X^d$ (otherwise $\Phi_p \mid X^{dp}$ and $\Phi_p \mid (X^{dp} - 1)$ would imply $\Phi_p \mid 1$, contradicting $\deg \Phi_p = p - 1 \ge 2$).
   - **Distinct roots of $\Phi_p(Z)$ in $\mathbb{Z}[X]/(\Phi_p(X))$:** For $1 \le d_1 < d_2 < p$, factoring $X^{d_2} - X^{d_1} = X^{d_1}(X^{d_2 - d_1} - 1)$ and invoking `phiP_prime` shows $\Phi_p(X) \nmid (X^{d_2} - X^{d_1})$, so $X, X^2, \dots, X^{p-1}$ are pairwise distinct modulo $\Phi_p(X)$. Moreover, for each $1 \le d < p$, $(X^d - 1)\Phi_p(X^d) = X^{dp} - 1 \equiv 0 \pmod{\Phi_p(X)}$, so `phiP_prime` and $\Phi_p \nmid (X^d - 1)$ force $\Phi_p(X) \mid \Phi_p(X^d)$.
   - **Factorization and evaluation at $Z = 1$:** By repeated synthetic linear division $F(b) - F(a) = (b - a) G(b)$ over the integral domain $\mathbb{Z}[X]/(\Phi_p(X))$ (`rEval_prod_roots_mod_phiP`), the monic polynomial $\Phi_p(Z)$ of degree $p - 1$ satisfies $\Phi_p(b) \equiv \prod_{d=1}^{p-1} (b - X^d) \pmod{\Phi_p(X)}$ for every $b \in \mathbb{Z}[X]$. Setting $b = 1$ yields
     $$
     \prod_{d=1}^{p-1} (1 - X^d) \;\equiv\; \Phi_p(1) \;=\; p \pmod{\Phi_p(X)}.
     $$

Since $\binom{m}{2} = 2k(4k + 1)$ is even,
$$
P(X)^2 \;=\; \prod_{\substack{r, s \in R \\ r \neq s}} (X^r - X^s)
\;\equiv\; \prod_{\substack{r, s \in R \\ r \neq s}} X^r \bigl(1 - X^{(s - r) \bmod p}\bigr)
\;=\; X^{(m - 1) \sum_{r \in R} r} \Bigl(\prod_{d=1}^{p-1} (1 - X^d)\Bigr)^{2k}
\;\equiv\; 1 \cdot p^{2k} \pmod{\Phi_p(X)}.
$$
Factoring $P(X)^2 - p^{2k} = (P(X) - p^k)(P(X) + p^k)$ and applying `phiP_prime` gives (`exists_eps_polyP_mod_phiP`):
$$
\exists\, \varepsilon \in \{+1, -1\} \quad \text{such that} \quad P(X) \;\equiv\; \varepsilon p^k \pmod{\Phi_p(X)}.
$$

### Step 3: Shift $X = 1 - T$ Pins Down $\varepsilon = (-1)^k$ (`polyP_mod_phiP_exact_sign`)
Applying the ring automorphism $X \mapsto 1 - T$ gives $\Psi_p(T) \mid (P(1 - T) - \varepsilon p^k)$.
- Write $\Psi_p(T) = T^{p-1} + p H(T)$ (`psiP_eq_T_pow_add_p_mul_polyH`), where $H(T) = \sum_{j=0}^{p-2} (-1)^j \frac{1}{p}\binom{p}{j+1} T^j \in \mathbb{Z}[T]$ has constant term $H(0) = 1$. Then $p H(T) \equiv -T^{p-1} \pmod{\Psi_p(T)}$, so
  $$
  p^k H(T)^k \;\equiv\; (-1)^k T^{k(p - 1)} \pmod{\Psi_p(T)}.
  $$
- For each pair $(i, j)$ with $1 \le i < j \le m$, $(1 - T)^{r_j} - (1 - T)^{r_i}$ has constant term $1 - 1 = 0$, hence equals $T \cdot U_{ij}(T)$ with $U_{ij}(0) = r_i - r_j = -(r_j - r_i)$. Since there are $N = \binom{m}{2} = k(p - 1)$ (even!) pairs, $P(1 - T) = T^N U(T)$ where $U(T) = \prod_{i < j} U_{ij}(T)$ has
  $$
  U(0) \;=\; (-1)^N \prod_{1 \le i < j \le m} (r_j - r_i) \;\equiv\; \prod_{1 \le i < j \le m} (j^2 - i^2) \;\equiv\; +1 \pmod p
  $$
  by Corollary 2.5 (`full_diff_sq_prod_mod8_eq3`).

Multiplying $T^N U(T) \equiv \varepsilon p^k \pmod{\Psi_p(T)}$ by $H(T)^k$ gives
$$
\Psi_p(T) \;\bigm|\; T^N \bigl(U(T) H(T)^k - \varepsilon (-1)^k\bigr) \quad \text{in } \mathbb{Z}[T].
$$
Because $\Psi_p(T)$ is prime in $\mathbb{Z}[T]$ (as the image of the prime polynomial $\Phi_p(X)$ under the ring automorphism $X \mapsto 1 - T$) and $\deg \Psi_p = p - 1 \ge 2$ with $\Psi_p(0) = p \neq 0$, we have $\Psi_p(T) \nmid T$, so $\Psi_p(T) \mid T^N V(T) \implies \Psi_p(T) \mid V(T)$. (Concretely, `cancel_T_pow_dvd_psiP` proves this directly by induction on $N$: from $T^{N+1} V(T) = \Psi_p(T) W(T)$ in $\mathbb{Z}[T]$, comparing constant terms gives $0 = p \cdot W(0)$, hence $W(0) = 0$, so $W(T) = T W'(T)$ and canceling $T$ in $\mathbb{Z}[T]$ yields $T^N V(T) = \Psi_p(T) W'(T)$.)

Therefore $\Psi_p(T) \mid (U(T) H(T)^k - \varepsilon (-1)^k)$. Taking constant terms (`dvd_coeff_zero_of_psiP_dvd`, using $\Psi_p(0) = p$) yields $p \mid (U(0) \cdot 1^k - \varepsilon (-1)^k)$, so $1 \equiv \varepsilon (-1)^k \pmod p$. Since $p \ge 11$ and $\varepsilon (-1)^k \in \{+1, -1\}$, we conclude
$$
\varepsilon \;=\; (-1)^k.
$$

### Step 4: Chebyshev Lift $X = Y^2$ and Dyadic Bisection Force $2 \mid N_2(p)$ (`Chebyshev.lean`, `n2_even_mod8_eq3`)
Define the monic Chebyshev-type polynomials $S_d(u) \in \mathbb{Z}[u]$ by
$$
S_0(u) = 0, \qquad S_1(u) = 1, \qquad S_{d+2}(u) = u S_{d+1}(u) - S_d(u).
$$
They satisfy $\deg S_d = d - 1$ for $d \ge 1$ (`chebS_deg_lead`), $S_d(2) = d$ (`chebS_eval_two`), $S_2(0) = 0$ (`chebS_eval_zero_two`), and the **Cassini interlacing identity** (`chebS_cassini`):
$$
S_d(u)^2 - S_{d-1}(u)\, S_{d+1}(u) \;=\; 1 \qquad (d \ge 1).
$$
For any polynomial $A(u) \in \mathbb{Z}[u]$ of degree $\le n$, define its palindromic lift $\operatorname{lift}_n(A)(Y) = Y^n A(Y + Y^{-1}) \in \mathbb{Z}[Y]$ (`polyLiftCheb`). It satisfies:
- $\operatorname{lift}_{n_1 + n_2}(AB) = \operatorname{lift}_{n_1}(A) \cdot \operatorname{lift}_{n_2}(B)$ when $\deg A \le n_1, \deg B \le n_2$ (`polyLiftCheb_mul`),
- $(Y^2 - 1) \operatorname{lift}_{d-1}(S_d) = Y^{2d} - 1$ for all $d \ge 1$ (`polyLiftCheb_chebS`),
- $\operatorname{lift}_{p-1}(S_p) = \Phi_p(Y^2)$ (`polyLiftCheb_chebS_p`),
- $\operatorname{lift}_2(4 - u^2) = -(Y^2 - 1)^2$ (`polyLiftCheb_four_sub_sq`),
- **Descent (`chebS_dvd_of_lift_dvd`)**: if $\deg A \le M$ and $\Phi_p(Y^2) \mid \operatorname{lift}_M(A)$ in $\mathbb{Z}[Y]$, then $S_p(u) \mid A(u)$ in $\mathbb{Z}[u]$ (proved by monic Euclidean division $A = S_p Q + R$ with $\deg R < p - 1$: if $R \neq 0$, then $\Phi_p(Y^2) \mid \operatorname{lift}_M(R) = Y^{M - \deg R}\operatorname{lift}_{\deg R}(R)$, whose top degree is $M + \deg R$ while canceling $Y$ via $\Phi_p(0) = 1$ yields $\Phi_p(Y^2) \mid \operatorname{lift}_{\deg R}(R)$ of degree $2\deg R < 2(p - 1) = \deg \Phi_p(Y^2)$, contradiction).

Now substitute $X = Y^2$ (`polyCompSq`) into $P(X) \equiv (-1)^k p^k \pmod{\Phi_p(X)}$. For each pair $(i, j)$ ($1 \le i < j \le m$), set $d_{ij} = |r_j - r_i| \in \{1, \dots, p - 1\}$ and $m_{ij} = \min(r_i, r_j)$. Then
$$
Y^{2 r_j} - Y^{2 r_i} \;=\; (-1)^{[r_i > r_j]} \cdot Y^{2 m_{ij}} \cdot (Y^2 - 1) \cdot \operatorname{lift}_{d_{ij} - 1}(S_{d_{ij}}).
$$
Let $L = k(4k + 1)$ (so $\binom{m}{2} = 2L$ and $L \equiv k \pmod 2$), $A = \sum_{i < j} 2 m_{ij}$, $D_{ds} = \sum_{i < j} (d_{ij} - 1)$, $M = 2L + D_{ds} = \sum_{i < j} d_{ij}$, and
$$
F(u) \;=\; (4 - u^2)^L \prod_{1 \le i < j \le m} S_{d_{ij}}(u) \;\in\; \mathbb{Z}[u] \qquad (\deg F \le M).
$$
Taking the product over all $2L$ pairs and using $(Y^2 - 1)^{2L} = (-1)^L \operatorname{lift}_{2L}((4 - u^2)^L)$ gives
$$
P(Y^2) \;=\; (-1)^{N_2(p) + L} \cdot Y^A \cdot \operatorname{lift}_M(F)
\;=\; (-1)^{N_2(p) + k} \cdot Y^A \cdot \operatorname{lift}_M(F).
$$
Since $2 m_{ij} + d_{ij} = r_i + r_j$ for every pair,
$$
A + M \;=\; \sum_{1 \le i < j \le m} (r_i + r_j) \;=\; (m - 1) \sum_{r \in R} r \;=\; 4k \sum_{r \in R} r.
$$
Because $p \mid \sum_{r \in R} r$, we have **$2p \mid (A + M)$**, so $Y^{A + M} \equiv 1 \pmod{\Phi_p(Y^2)}$.

Suppose for contradiction that **$N_2(p)$ is odd**. Then $(-1)^{N_2(p) + k} = -(-1)^k$. Multiplying
$$
-(-1)^k Y^A \operatorname{lift}_M(F) \;\equiv\; (-1)^k p^k \pmod{\Phi_p(Y^2)}
$$
by $-(-1)^k Y^M$ and reducing $Y^{A + M} \equiv 1 \pmod{\Phi_p(Y^2)}$ yields
$$
\Phi_p(Y^2) \;\bigm|\; \operatorname{lift}_M(F) + p^k Y^M \;=\; \operatorname{lift}_M\bigl(F(u) + p^k\bigr).
$$
By `chebS_dvd_of_lift_dvd`, we obtain $F(u) + c = S_p(u) G(u)$ in $\mathbb{Z}[u]$ for some $G(u) \in \mathbb{Z}[u]$, where $c = p^k \ge 1$.

We now derive a contradiction via **exact integer dyadic bisection** (`chebS_not_dvd_pos_plus_const`, `A309012/Chebyshev.lean:1293`):
- **Scaled dyadic evaluation and explicit coefficient bounds:** For any polynomial $Q(u) = \sum_{i=0}^D c_i u^i \in \mathbb{Z}[u]$ (with $c_i = 0$ for $i > D$) and any dyadic rational $a / 2^n \in [0, 2]$ ($0 \le a \le 2 \cdot 2^n$), define the exact integer
  $$
  \widetilde{Q}_D(a, n) \;=\; \sum_{i=0}^D c_i\, a^i\, (2^n)^{D - i} \;=\; (2^n)^D Q(a / 2^n) \;\in\; \mathbb{Z} \qquad (\text{\texttt{polyEvalDyadic}}),
  $$
  together with the explicit integer norm and Lipschitz bounds on $[0, 2]$:
  $$
  \|Q\|_{2, D} \;=\; \sum_{i=0}^D |c_i|\, 2^i \quad (\text{\texttt{polyNorm2}}), \qquad
  \operatorname{Lip}_2(Q, D) \;=\; \sum_{i=0}^D |c_i|\, i\, 2^i \quad (\text{\texttt{polyLip2}}).
  $$
  Directly from the triangle inequality and the binomial bound $(a + 2)^i - a^i \le 2 i (a + 2)^{i - 1}$ (`nat_pow_add2_sub_le`), for $0 \le a \le 2 \cdot 2^n$ (`polyEvalDyadic_abs_le`) and $a + 2 \le 2 \cdot 2^n$, $D \ge 1$ (`polyEvalDyadic_lipschitz`):
  $$
  \bigl|\widetilde{Q}_D(a, n)\bigr| \;\le\; \|Q\|_{2, D}\, (2^n)^D, \qquad
  \bigl|\widetilde{Q}_D(a + 2, n) - \widetilde{Q}_D(a, n)\bigr| \;\le\; 2 \operatorname{Lip}_2(Q, D)\, (2^n)^{D - 1}.
  $$
- **Denominator-clearing degree bound and bisection depth:** We have $\deg F \le D_F := 2L + D_{ds} = M$ and $\deg G \le D_G := \operatorname{length}(G)$ (every coefficient of $G$ beyond $D_G$ is $0$). Set the common denominator-clearing degree bound
  $$
  D_{\mathrm{tot}} \;=\; \max\bigl(D_F,\, p + D_G\bigr) \;\ge\; p.
  $$
  Since $\deg S_p = p - 1 < p$ and $\deg G \le D_G \le D_{\mathrm{tot}} - p$, evaluating $F(u) + c = S_p(u) G(u)$ at degree $D_{\mathrm{tot}}$ (`polyEvalDyadic_mul`, `polyEvalDyadic_add`, `polyEvalDyadic_const`) gives the exact integer identity
  $$
  \widetilde{F}_{D_{\mathrm{tot}}}(a + 2, n) + c \cdot (2^n)^{D_{\mathrm{tot}}}
  \;=\; \widetilde{(S_p)}_p(a + 2, n) \cdot \widetilde{G}_{D_{\mathrm{tot}} - p}(a + 2, n).
  $$
  Define the explicit positive integer constants
  $$
  M_S \;=\; 1 + \sum_{d=0}^p \|S_d\|_{2, p}, \qquad
  L_S \;=\; 1 + \sum_{d=0}^p \operatorname{Lip}_2(S_d, p), \qquad
  M_G \;=\; 1 + \|G\|_{2, D_{\mathrm{tot}} - p},
  $$
  and choose bisection depth $n = 4 L_S^2 + 2 M_S L_S + 2 L_S M_G + 10$, so $2^n > n > 4 L_S^2 + 2 M_S L_S + 2 L_S M_G$ (`nat_lt_two_pow`).
- **Bisection and Cassini interlacing:** At $a = 2 \cdot 2^n$ ($u = 2$), $\widetilde{(S_d)}_p(2 \cdot 2^n, n) = d \cdot (2^n)^p > 0$ for all $1 \le d \le p$; at $a = 0$ ($u = 0$), $\widetilde{(S_2)}_p(0, n) = 0 \le 0$. Binary search (`bisectCheb_spec`) produces an integer $a$ with $a + 2 \le 2 \cdot 2^n$ such that:
  - for all $1 \le d \le p$, $\widetilde{(S_d)}_p(a + 2, n) > 0$;
  - for at least one $1 \le d \le p$, $\widetilde{(S_d)}_p(a, n) \le 0$.
  Let $d_0 \in \{2, \dots, p\}$ be the **least** index with $\widetilde{(S_{d_0})}_p(a, n) \le 0$ ($d_0 \ge 2$ since $S_1 = 1$). If $d_0 < p$, then by minimality $\widetilde{(S_{d_0 - 1})}_p(a, n) > 0$, and the Lipschitz bound across the step $a \to a + 2$ gives
  $$
  \bigl|\widetilde{(S_{d_0})}_p(a, n)\bigr| \;\le\; 2 L_S (2^n)^{p - 1} \;<\; (2^n)^p.
  $$
  Evaluating the Cassini identity $S_{d_0}^2 - S_{d_0 - 1} S_{d_0 + 1} = 1$ at $(a, n)$ with degree $2p$:
  $$
  \widetilde{(S_{d_0})}_p(a, n)^2 - \widetilde{(S_{d_0 - 1})}_p(a, n)\, \widetilde{(S_{d_0 + 1})}_p(a, n) \;=\; (2^n)^{2p}.
  $$
  Since $\widetilde{(S_{d_0})}_p(a, n)^2 < (2^n)^{2p}$ and $\widetilde{(S_{d_0 - 1})}_p(a, n) > 0$, we must have $\widetilde{(S_{d_0 + 1})}_p(a, n) < 0$. Applying the Lipschitz bound to $S_{d_0 + 1}$ (which is $> 0$ at $a + 2$) gives $|\widetilde{(S_{d_0 + 1})}_p(a, n)| \le 2 L_S (2^n)^{p - 1}$, while $|\widetilde{(S_{d_0 - 1})}_p(a, n)| \le M_S (2^n)^p$. Plugging all three bounds into Cassini yields
  $$
  (2^n)^{2p} \;\le\; 4 L_S^2 (2^n)^{2p - 2} + 2 M_S L_S (2^n)^{2p - 1} \;\le\; (4 L_S^2 + 2 M_S L_S)(2^n)^{2p - 1} \;<\; (2^n)^{2p},
  $$
  a contradiction!
- **Final contradiction:** Hence $d_0 = p$, so $0 < \widetilde{(S_p)}_p(a + 2, n) \le 2 L_S (2^n)^{p - 1}$. Meanwhile, at $a + 2 \le 2 \cdot 2^n$, we have $\widetilde{(4 - u^2)}_2(a + 2, n) = 4(2^n)^2 - (a + 2)^2 \ge 0$ and every factor $\widetilde{(S_d)}_{d - 1}(a + 2, n) > 0$ (since $(2^n)^{p - (d - 1)} \widetilde{(S_d)}_{d - 1}(a + 2, n) = \widetilde{(S_d)}_p(a + 2, n) > 0$), so $\widetilde{F}_{D_{\mathrm{tot}}}(a + 2, n) = (2^n)^{D_{\mathrm{tot}} - D_F} \widetilde{F}_{D_F}(a + 2, n) \ge 0$. Because $c \ge 1$ and $|\widetilde{G}_{D_{\mathrm{tot}} - p}(a + 2, n)| \le M_G (2^n)^{D_{\mathrm{tot}} - p}$, our degree-$D_{\mathrm{tot}}$ identity gives
  $$
  (2^n)^{D_{\mathrm{tot}}} \;\le\; \widetilde{F}_{D_{\mathrm{tot}}}(a + 2, n) + c (2^n)^{D_{\mathrm{tot}}}
  \;=\; \bigl|\widetilde{(S_p)}_p(a + 2, n) \cdot \widetilde{G}_{D_{\mathrm{tot}} - p}(a + 2, n)\bigr|
  \;\le\; 2 L_S M_G (2^n)^{D_{\mathrm{tot}} - 1}
  \;<\; (2^n)^{D_{\mathrm{tot}}},
  $$
  a contradiction!

Thus $2 \mid N_2(p)$, and therefore $N_{16}(p) \equiv (p - 3)/8 \pmod 2$ for every prime $p \equiv 3 \pmod 8$. $\blacksquare$

---

## 5. Exact Correspondence to Lean 4 Formalization

| Mathematical Result | Lean 4 File & Line | Lean 4 Declaration |
| :--- | :--- | :--- |
| Definitions $N_{16}(p)$, $N_e(p)$, $\operatorname{legPosCount}(p)$ | `A309012/Basic.lean` | `N16`, `Npow`, `legPosCount` |
| Fermat, Wilson, primitive root, Gauss's Lemma, Euler's criterion | `A309012/Basic.lean` | `fermat_little`, `wilson`, `exists_primitive_root`, `gauss_lemma`, `euler_criterion` |
| Half-range difference lemma (Lemma 2.1) | `A309012/HalfRangeDiff.lean:463` | `halfRange_lt_parity`, `halfSumGtCount_even` |
| Intra-fiber difference-of-squares product (Theorem 2.2) | `A309012/HalfRangeDiff.lean:1078` | `sameFiberPairs_prod_general`, `intra_fiber_prod_mod4_eq1` |
| Full difference-of-squares products ($p \equiv 1 \pmod 4$, $3 \pmod 8$) | `A309012/HalfRangeDiff.lean:1652` | `full_diff_sq_prod_mod4_eq1`, `full_diff_sq_prod_mod8_eq3` |
| Roots-of-unity discriminant (Lemma 3.1) | `A309012/CaseMod4Eq1.lean` | `disc_roots_of_unity` |
| Master parity formula for $p \equiv 1 \pmod 4$ (Theorem 3.2) | `A309012/CaseMod4Eq1.lean:639` | `master_parity_mod4_eq1` |
| Quarter-range QR sign congruence (Lemma 3.3) | `A309012/CaseMod4Eq1.lean:1538` | `two_pow_quarter_mod8_eq1` |
| **Part 1** ($p \equiv 1 \pmod{16}$) | `A309012/CaseMod4Eq1.lean:1854` | `a309012_mod16_eq1` |
| **Part 2** ($p \equiv 9 \pmod{16}$) | `A309012/CaseMod4Eq1.lean:1882` | `a309012_mod16_eq9` |
| **Part 3a** ($p \equiv 5 \pmod 8$) | `A309012/CaseMod4Eq1.lean:1939` | `a309012_mod8_eq5` |
| Gauss's Lemma in $\mathbb{Z}[X]$, Eisenstein irreducibility, primality of $\Phi_p(X)$ | `A309012/PolyRing.lean` | `gauss_lemma_poly`, `psiP_irred`, `phiP_irred`, `phiP_prime` |
| $T^N$-cancellation modulo $\Psi_p(T)$ | `A309012/PolyRing.lean:1951` | `cancel_T_pow_dvd_psiP`, `dvd_coeff_zero_of_psiP_dvd` |
| Chebyshev $S_d$, Cassini identity, palindromic lift & descent | `A309012/Chebyshev.lean` | `chebS_cassini`, `polyLiftCheb_chebS_p`, `chebS_dvd_of_lift_dvd` |
| Exact dyadic bisection obstruction $S_p \nmid (F + c)$ | `A309012/Chebyshev.lean:1293` | `bisectCheb_spec`, `chebS_not_dvd_pos_plus_const` |
| Permutation reduction $N_{16}(p) \equiv N_2(p) + (p-3)/8 \pmod 2$ | `A309012/CaseMod8Eq3.lean` | `n16_mod2_eq_n2_add_k` |
| Paley difference set & $P(X)^2 \equiv p^{2k} \pmod{\Phi_p(X)}$ | `A309012/CaseMod8Eq3.lean` | `sum_qrList_dvd_p`, `paleyCount_eq`, `prod_one_sub_x_pow_mod_phiP`, `polyP_sq_mod_phiP` |
| Shift $X = 1 - T$ pins sign $\varepsilon = (-1)^k$ | `A309012/CaseMod8Eq3.lean` | `polyP_mod_phiP_exact_sign` |
| Evenness of $N_2(p)$ ($p \equiv 3 \pmod 8$, $p \ge 11$) | `A309012/CaseMod8Eq3.lean:2558` | `n2_even_mod8_eq3` |
| **Part 3b** ($p \equiv 3 \pmod 8$) | `A309012/CaseMod8Eq3.lean:3037` | `a309012_mod8_eq3` |
| **Complete unified OEIS A309012 theorem** | `A309012.lean:41` | `a309012_mod8_eq3_or_5`, `oeis_a309012_conjecture` |
