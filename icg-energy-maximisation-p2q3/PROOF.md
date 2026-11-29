# Complete Proof of Roldán's Conjecture 1.3 (arXiv:2604.09491)

**Theorem (Resolution & Sharp Strengthening of Roldán's Conjecture 1.3).**
Let $n = p^2 q^3$, where $p$ and $q$ are distinct primes with $q \ge 3$ (in particular, **every** pair of distinct odd primes, and also $p = 2$ with any odd prime $q \ge 3$). Let
$$\mathcal{D}^* = \{1,\, p^2,\, pq,\, q^2,\, p^2 q^2,\, p q^3\}.$$
Then $\mathcal{D}^*$ is the **unique** maximiser of the graph energy $E(p^2 q^3, \mathcal{D})$ of the integral circulant graph $\operatorname{ICG}(p^2 q^3, \mathcal{D})$ over all proper divisor sets $\mathcal{D} \subseteq \operatorname{div}(p^2 q^3) \setminus \{p^2 q^3\}$:
$$E(p^2 q^3, \mathcal{D}) < E(p^2 q^3, \mathcal{D}^*) \qquad \text{for every } \mathcal{D} \neq \mathcal{D}^*.$$
Moreover, the condition $q \ge 3$ is **sharp**: when $q = 2$ and $p \ge 3$ is any odd prime, the distinct proper divisor set
$$\mathcal{D}' = \{1,\, 2,\, 4,\, p^2,\, 2p^2,\, 4p^2,\, 8p\} \neq \mathcal{D}^*$$
achieves the exact same maximal energy $E(8p^2, \mathcal{D}') = E(8p^2, \mathcal{D}^*) = 54p^2 - 80p + 40$ (while having a distinct spectrum, so $\operatorname{ICG}(8p^2, \mathcal{D}') \not\cong \operatorname{ICG}(8p^2, \mathcal{D}^*)$).

---

## 1. Exact Verbatim Statement of the Conjecture

From Diego Gerardo Roldán, *"Graph Energy Maximisation for Integral Circulant Graphs of Order $n = p^2 q^3$"*, arXiv:2604.09491v1 (10 April 2026):

> **Conjecture 1.3 (Universality).** For every pair of distinct odd primes $(p, q)$, the set $\mathcal{D}^* = \{1, p^2, pq, q^2, p^2 q^2, pq^3\}$ is the unique maximiser of $E(p^2 q^3, \mathcal{D})$ over all nonempty $\mathcal{D} \subseteq \operatorname{div}(p^2 q^3) \setminus \{p^2 q^3\}$.

Roldán proved unconditionally:
- **Theorem 1.1 (Kronecker factorisation):** exact closed-form eigenvalues of $\operatorname{ICG}(p^2 q^3, \mathcal{D}^*)$, factoring into a $p$-factor and a $q$-factor for $b \le 2$;
- **Theorem 1.2 (Closed-form energy):** the exact polynomial formula
  $$E(p^2 q^3, \mathcal{D}^*) = (5p^2 - 8p + 4)(q - 1)(3q^2 - 2q + 1) + (p - 1)(2p - 1)(q^3 - 2q^2 + 2q - 2) + (p^2 - 2p + 2)(q - 1)(q^2 + 1) + (p - 1)q^3;$$
- **Proposition 1.4:** exhaustive verification of Conjecture 1.3 reported in Roldán [Prop. 1.4, Table 2] for $437$ distinct odd prime pairs $(p, q)$ with $p^2 q^3 \le 10^8$.

---

## 2. Conceptual Explanation: Why $\mathcal{D}^*$ Is a Checkerboard and Why Kronecker Separation Happens

Identify each divisor $d = p^c q^f \mid p^2 q^3$ with its exponent pair $(c, f) \in \{0, 1, 2\} \times \{0, 1, 2, 3\}$. Proper divisors correspond to $(c, f) \neq (2, 3)$, so any divisor set $\mathcal{D} \subseteq \operatorname{div}(p^2 q^3) \setminus \{p^2 q^3\}$ corresponds bijectively to a binary indicator matrix $X = X_{\mathcal{D}} \in \{0, 1\}^{3 \times 4}$ with $X_{2,3} = 0$.

Under this identification, Roldán's set $\mathcal{D}^*$ is **precisely the even-parity checkerboard**:
$$X^*_{c,f} = \begin{cases} 1 & \text{if } c + f \equiv 0 \pmod 2, \\ 0 & \text{if } c + f \equiv 1 \pmod 2. \end{cases}$$
Notice that $(2, 3)$ has $2 + 3 = 5 \equiv 1 \pmod 2$, so forbidding the improper divisor $n = p^2 q^3$ leaves the even-parity checkerboard completely intact.

This immediately answers Roldán's open question in Remark 2.1 ("*Understanding why $\mathcal{D}^*$ produces this separation — while generic divisor sets do not*"):
1. Because $X^* = \mathbf{1}_{c \text{ even}}\mathbf{1}_{f \text{ even}}^T + \mathbf{1}_{c \text{ odd}}\mathbf{1}_{f \text{ odd}}^T$ has parity rank $2$, every eigenvalue splits as $\lambda_{a,b}(\mathcal{D}^*) = \Pi_a \Phi_b + \Xi_a \Psi_b$, where $\Phi_b = B_{b,0} + B_{b,2}$ and $\Psi_b = B_{b,1} + B_{b,3}$.
2. By Ramanujan orthogonality $\sum_{d \mid q^3} c(q^b, d) = 0$ for every $b < 3$, we have $\Phi_b + \Psi_b = 0$, i.e. $\Phi_b = -\Psi_b$ for all $b \in \{0, 1, 2\}$. Hence $\lambda_{a,b}(\mathcal{D}^*) = (\Xi_a - \Pi_a)\Psi_b$ separates into a pure $p$-factor and a pure $q$-factor unconditionally for all $b \le 2$.

---

## 3. Exact Matrix Reduction

By So (2006) and Klotz–Sander (2007), the adjacency eigenvalues of $\operatorname{ICG}(n, \mathcal{D})$ are $\lambda_j(\mathcal{D}) = \sum_{d \in \mathcal{D}} c(j, n/d)$ for $j = 0, \dots, n - 1$, where $c(j, m) = \sum_{d \mid \gcd(j, m)} d\,\mu(m/d)$ is the Ramanujan sum.

For $n = p^2 q^3$ with distinct primes $p \neq q$:
- Every $j \in \{0, \dots, n-1\}$ satisfies $\gcd(j, n) = p^a q^b$ for a unique $(a, b) \in \{0, 1, 2\} \times \{0, 1, 2, 3\}$.
- There are exactly $\varphi(p^{2-a})\varphi(q^{3-b})$ indices $j$ in the $(a, b)$-class, all sharing the same eigenvalue
  $$\lambda_{a,b}(\mathcal{D}) = \sum_{(c,f) \in \mathcal{D}} c(p^a, p^{2-c})\, c(q^b, q^{3-f}).$$
- Pulling the positive totients $\varphi(p^{2-a}) > 0$ and $\varphi(q^{3-b}) > 0$ inside the absolute value yields the exact **symmetric matrix $\ell_1$-norm** identity:
  $$E(p^2 q^3, \mathcal{D}) = \bigl\|M_p(p)\, X_{\mathcal{D}}\, M_q(q)^T\bigr\|_1,$$
  where $\|T\|_1 := \sum_{a=0}^2 \sum_{b=0}^3 |T_{a,b}|$, and $M_p(p) \in \mathbb{Z}^{3 \times 3}$, $M_q(q) \in \mathbb{Z}^{4 \times 4}$ are the symmetric weighted Ramanujan matrices:
  $$M_p(p) = \begin{pmatrix} 0 & -p(p-1) & p(p-1) \\ -p(p-1) & (p-1)^2 & p-1 \\ p(p-1) & p-1 & 1 \end{pmatrix}, \qquad M_q(q) = \begin{pmatrix} 0 & 0 & -q^2(q-1) & q^2(q-1) \\ 0 & -q^2(q-1) & q(q-1)^2 & q(q-1) \\ -q^2(q-1) & q(q-1)^2 & (q-1)^2 & q-1 \\ q^2(q-1) & q(q-1) & q-1 & 1 \end{pmatrix}.$$

---

## 4. Proof of Conjecture 1.3 via Shifted-Monomial Matrix Decomposition

### Step 1: Exact Polynomial Expansion in $x = p - 2 \ge 0$ and $y = q - 3 \ge 0$

Write $p = x + 2$ and $q = y + 3$ with integers $x, y \ge 0$. Expanding $M_p(x + 2)$ and $M_q(y + 3)$ entrywise gives
$$M_p(x + 2) = \alpha^{(0)} + x\,\alpha^{(1)} + x^2\,\alpha^{(2)}, \qquad M_q(y + 3) = \beta^{(0)} + y\,\beta^{(1)} + y^2\,\beta^{(2)} + y^3\,\beta^{(3)},$$
with the seven **constant** symmetric integer matrices:

$$\alpha^{(0)} = \begin{pmatrix} 0 & -2 & 2 \\ -2 & 1 & 1 \\ 2 & 1 & 1 \end{pmatrix}, \quad
\alpha^{(1)} = \begin{pmatrix} 0 & -3 & 3 \\ -3 & 2 & 1 \\ 3 & 1 & 0 \end{pmatrix}, \quad
\alpha^{(2)} = \begin{pmatrix} 0 & -1 & 1 \\ -1 & 1 & 0 \\ 1 & 0 & 0 \end{pmatrix},$$

$$\beta^{(0)} = \begin{pmatrix} 0 & 0 & -18 & 18 \\ 0 & -18 & 12 & 6 \\ -18 & 12 & 4 & 2 \\ 18 & 6 & 2 & 1 \end{pmatrix}, \quad
\beta^{(1)} = \begin{pmatrix} 0 & 0 & -21 & 21 \\ 0 & -21 & 16 & 5 \\ -21 & 16 & 4 & 1 \\ 21 & 5 & 1 & 0 \end{pmatrix},$$

$$\beta^{(2)} = \begin{pmatrix} 0 & 0 & -8 & 8 \\ 0 & -8 & 7 & 1 \\ -8 & 7 & 1 & 0 \\ 8 & 1 & 0 & 0 \end{pmatrix}, \quad
\beta^{(3)} = \begin{pmatrix} 0 & 0 & -1 & 1 \\ 0 & -1 & 1 & 0 \\ -1 & 1 & 0 & 0 \\ 1 & 0 & 0 & 0 \end{pmatrix}.$$

Consequently, for every indicator matrix $X \in \{0, 1\}^{3 \times 4}$ ($X_{2,3} = 0$) and every $x, y \ge 0$,
$$M_p(x + 2)\, X\, M_q(y + 3)^T = \sum_{i=0}^2 \sum_{j=0}^3 x^i y^j \, \bigl(\alpha^{(i)} X (\beta^{(j)})^T\bigr).$$

### Step 2: Triangle Inequality Majorant (Zero Case-Splitting on $p, q$)

Since $x^i y^j \ge 0$ for all $x, y \ge 0$, applying the triangle inequality entrywise and summing over $(a, b) \in \{0, 1, 2\} \times \{0, 1, 2, 3\}$ yields the polynomial majorant:
$$E(p^2 q^3, \mathcal{D}) = \left\|\sum_{i=0}^2 \sum_{j=0}^3 x^i y^j \, \alpha^{(i)} X (\beta^{(j)})^T\right\|_1 \le \sum_{i=0}^2 \sum_{j=0}^3 x^i y^j \, \bigl\|\alpha^{(i)} X (\beta^{(j)})^T\bigr\|_1 =: U(X; x, y). \tag{$\star$}$$

### Step 3: Global Sign Alignment and Exact Equality at $X^*$

Let $\sigma^*_{a,b} := (-1)^{a+b+1}$. Direct evaluation of the $12$ constant $3 \times 4$ matrices $T^*_{i,j} := \alpha^{(i)} X^* (\beta^{(j)})^T$ shows that for **every** $(i, j) \in \{0, 1, 2\} \times \{0, 1, 2, 3\}$ and **every** $(a, b) \in \{0, 1, 2\} \times \{0, 1, 2, 3\}$,
$$\sigma^*_{a,b} \cdot \bigl(\alpha^{(i)} X^* (\beta^{(j)})^T\bigr)_{a,b} \ge 0.$$
Because all $12$ terms in the $(i, j)$-sum at every entry $(a, b)$ share the same sign $\sigma^*_{a,b}$ (or are zero), there is zero cancellation in the triangle inequality $(\star)$ at $X = X^*$. Therefore $(\star)$ holds with **exact equality** at $\mathcal{D}^*$:
$$E(p^2 q^3, \mathcal{D}^*) = U(X^*; x, y) = \sum_{i=0}^2 \sum_{j=0}^3 x^i y^j \, \bigl\|\alpha^{(i)} X^* (\beta^{(j)})^T\bigr\|_1.$$
(Expanding this 12-term polynomial in $x = p - 2, y = q - 3$ simultaneously recovers Roldán's Theorem 1.2.)

### Step 4: Term-by-Term Strict Dominance Across All 12 Constant Coefficient Matrices

Remarkably, **every single one** of the $12$ constant-matrix problems $(i, j) \in \{0, 1, 2\} \times \{0, 1, 2, 3\}$ has $X^*$ as its **strict unique maximiser** over all $2^{11} = 2048$ indicator matrices $X \in \{0, 1\}^{3 \times 4}$ with $X_{2,3} = 0$:

$$\bigl\|\alpha^{(i)} X (\beta^{(j)})^T\bigr\|_1 < \bigl\|\alpha^{(i)} X^* (\beta^{(j)})^T\bigr\|_1 \qquad \forall\, X \neq X^*,\;\forall\, (i, j) \in \{0, 1, 2\} \times \{0, 1, 2, 3\}.$$

#### Elementary 6-Line Hand Proof for the Leading Coefficient $(i, j) = (2, 3)$

To illustrate the mechanism behind the checkerboard maximality, observe that $(\alpha^{(2)} X (\beta^{(3)})^T)_{a,b}$ consists entirely of $1$-term, $2$-term, and $4$-term alternating differences of $X_{c,f} \in \{0, 1\}$ (with $X_{2,3} = 0$):
- Six boundary entries have magnitude $\le 1$: $|X_{0,0}|$, $|X_{0,1} - X_{0,0}|$, $|X_{0,2} - X_{0,1}|$, $|X_{0,3} - X_{0,2}|$, $|X_{1,0} - X_{0,0}|$, $|X_{2,0} - X_{1,0}| \le 1$.
- Six interior entries are $2 \times 2$ checkerboard differences $|(X_{c,f} + X_{c+1,f+1}) - (X_{c+1,f} + X_{c,f+1})| \le 2$, with the $(0, 0)$-entry being $|(X_{2,3} + X_{1,2}) - (X_{2,2} + X_{1,3})| = |X_{1,2} - (X_{2,2} + X_{1,3})| \le 2$.

Summing these $12$ bounds yields $\|\alpha^{(2)} X (\beta^{(3)})^T\|_1 \le 6 \cdot 1 + 6 \cdot 2 = 18$. Equality requires every bound to be tight simultaneously:
1. Tightness at $(0,0)$ with $X_{2,3} = 0$ forces $X_{1,2} = 0, X_{2,2} = 1, X_{1,3} = 1$.
2. Tightness at $(0,1)$ then forces $X_{1,1} = 1, X_{2,1} = 0$; at $(0,2)$ forces $X_{2,0} = 1, X_{1,0} = 0$.
3. Tightness at $(1,0)$ forces $X_{0,2} = 1, X_{0,3} = 0$; at $(1,1)$ forces $X_{0,1} = 0$; at $(1,2)$ forces $X_{0,0} = 1$.

Thus $\|\alpha^{(2)} X (\beta^{(3)})^T\|_1 \le 18$, with equality **if and only if** $X = X^*$ (and minimum gap $2$).

#### Complete Table of All 12 Coefficient Matrices

In [lean/Proof.lean](lean/Proof.lean), the Lean 4 kernel directly verifies the strict dominance inequalities $\|\alpha^{(i)} X (\beta^{(j)})^T\|_1 < \|\alpha^{(i)} X^* (\beta^{(j)})^T\|_1$ for all $2047$ masks $X \neq X^*$ and all $12$ pairs $(i, j)$ in the $(p_0 = 2, q_0 = 3)$ shift (as well as the $q = 2$ global-maximality and two-maximiser bounds in Section 5). The exact values $\|\alpha^{(i)} X^* (\beta^{(j)})^T\|_1$ and exact minimum gaps $\min_{X \neq X^*} \bigl(\|\alpha^{(i)} X^* (\beta^{(j)})^T\|_1 - \|\alpha^{(i)} X (\beta^{(j)})^T\|_1\bigr)$ for both the $(p_0 = 2, q_0 = 3)$ and $(p_0 = 3, q_0 = 3)$ shifts are additionally computed and cross-checked in [scripts/verify.py](scripts/verify.py):

| $(i, j)$ | $\lVert T^*_{i,j} \rVert_1$ ($p \ge 2, q \ge 3$) | Min gap ($p \ge 2, q \ge 3$) | $\lVert T^*_{i,j} \rVert_1$ ($p \ge 3, q \ge 3$) | Min gap ($p \ge 3, q \ge 3$) |
| :---: | :---: | :---: | :---: | :---: |
| $(0, 0)$ | $458$ | $\mathbf{20}$ | $1384$ | $\mathbf{96}$ |
| $(0, 1)$ | $554$ | $\mathbf{34}$ | $1684$ | $\mathbf{136}$ |
| $(0, 2)$ | $222$ | $\mathbf{14}$ | $678$ | $\mathbf{56}$ |
| $(0, 3)$ | $30$ | $\mathbf{2}$ | $92$ | $\mathbf{8}$ |
| $(1, 0)$ | $660$ | $\mathbf{26}$ | $1192$ | $\mathbf{94}$ |
| $(1, 1)$ | $804$ | $\mathbf{44}$ | $1456$ | $\mathbf{128}$ |
| $(1, 2)$ | $324$ | $\mathbf{22}$ | $588$ | $\mathbf{54}$ |
| $(1, 3)$ | $44$ | $\mathbf{4}$ | $80$ | $\mathbf{8}$ |
| $(2, 0)$ | $266$ | $\mathbf{24}$ | $266$ | $\mathbf{24}$ |
| $(2, 1)$ | $326$ | $\mathbf{32}$ | $326$ | $\mathbf{32}$ |
| $(2, 2)$ | $132$ | $\mathbf{14}$ | $132$ | $\mathbf{14}$ |
| $(2, 3)$ | $18$ | $\mathbf{2}$ | $18$ | $\mathbf{2}$ |

### Step 5: Conclusion

For every $x = p - 2 \ge 0$, $y = q - 3 \ge 0$, and every $X \neq X^*$:
- The $(0, 0)$-term satisfies $\|\alpha^{(0)} X (\beta^{(0)})^T\|_1 < \|\alpha^{(0)} X^* (\beta^{(0)})^T\|_1$ (strictly, by at least $20$ for $p \ge 2, q \ge 3$, and by at least $96$ for $p \ge 3, q \ge 3$).
- Every other term $(i, j) \neq (0, 0)$ satisfies $x^i y^j \|\alpha^{(i)} X (\beta^{(j)})^T\|_1 \le x^i y^j \|\alpha^{(i)} X^* (\beta^{(j)})^T\|_1$ (strict whenever $x^i y^j > 0$).

Summing over all $(i, j)$ gives
$$E(p^2 q^3, \mathcal{D}) \le U(X; x, y) < U(X^*; x, y) = E(p^2 q^3, \mathcal{D}^*). \qquad \square$$

---

## 5. Sharpness at $q = 2$

When $q = 2$ and $p \ge 3$ is any odd prime ($n = 8p^2$), uniqueness fails: consider
$$\mathcal{D}' = \{1,\, 2,\, 4,\, p^2,\, 2p^2,\, 4p^2,\, 8p\} = (\mathcal{D}^* \setminus \{2p\}) \cup \{2, 2p^2\}.$$
Direct computation of the $12$ weighted eigenvalues $T_{a,b} = \varphi(p^{2-a})\varphi(2^{3-b})\lambda_{a,b}$ at $p = x + 2$ ($x \ge 0$), $q = 2$ yields:
- For $\mathcal{D}^*$:
  - $a = 0$: $[-8(x+2)(x+1),\, 4(x+2)(x+1),\, -6(x+2)(x+1),\, 2(x+2)(x+1)]$ (sum of $|\cdot|$: $20(x+2)(x+1)$),
  - $a = 1$: $[8(x+1)^2,\, -4(x+1)^2,\, 6(x+1)^2,\, -2(x+1)^2]$ (sum of $|\cdot|$: $20(x+1)^2$),
  - $a = 2$: $[-4(x^2+2x+2),\, 2(x^2+2x+2),\, -3(x^2+2x+2),\, 5x^2+18x+18]$ (sum of $|\cdot|$: $14x^2+36x+36$).
- For $\mathcal{D}'$:
  - $a = 0$: $[-8(x+2)(x+1),\, -4(x+2)(x+1),\, -2(x+2)(x+1),\, 6(x+2)(x+1)]$ (sum of $|\cdot|$: $20(x+2)(x+1)$),
  - $a = 1$: $[8(x+1)^2,\, 4(x+1)^2,\, 2(x+1)^2,\, -6(x+1)^2]$ (sum of $|\cdot|$: $20(x+1)^2$),
  - $a = 2$: $[-4(x^2+2x+2),\, -2(x^2+2x+2),\, -(x^2+2x+2),\, 7x^2+22x+22]$ (sum of $|\cdot|$: $14x^2+36x+36$).

Hence for **every** odd prime $p$,
$$E(8p^2, \mathcal{D}') = E(8p^2, \mathcal{D}^*) = 54p^2 - 80p + 40,$$
while the spectra differ — in particular, the vertex degrees (the largest adjacency eigenvalues, at $j = 0$, i.e. $(a, b) = (2, 3)$) satisfy
$$\lambda_0(\mathcal{D}') - \lambda_0(\mathcal{D}^*) = 2\bigl((p - 1)^2 + 1\bigr) > 0,$$
so $\operatorname{ICG}(8p^2, \mathcal{D}')$ and $\operatorname{ICG}(8p^2, \mathcal{D}^*)$ are non-cospectral (hence non-isomorphic).

Moreover, fixing $q = 2$ and expanding $M_p(x + 2) = \alpha^{(0)} + x\,\alpha^{(1)} + x^2\,\alpha^{(2)}$ ($x = p - 2 \ge 1$) against the constant matrix $M_q(2)$ gives the majorant
$$E(8p^2, \mathcal{D}) \le \|\alpha^{(0)} X_{\mathcal{D}} M_q(2)^T\|_1 + x\,\|\alpha^{(1)} X_{\mathcal{D}} M_q(2)^T\|_1 + x^2\,\|\alpha^{(2)} X_{\mathcal{D}} M_q(2)^T\|_1.$$
Exhaustive kernel verification over all $2048$ binary matrices $X$ shows that the three norms satisfy $\le 96$, $\le 136$, and $\le 54$ respectively, with the $i = 2$ norm strictly $< 54$ for every $X \notin \{X^*, X'\}$. Hence for every odd prime $p$ and every proper divisor set $\mathcal{D}$ of $8p^2$:
$$E(8p^2, \mathcal{D}) \le 96 + 136x + 54x^2 = 54p^2 - 80p + 40 = E(8p^2, \mathcal{D}^*) = E(8p^2, \mathcal{D}'),$$
with strict inequality whenever $\mathcal{D} \notin \{\mathcal{D}^*, \mathcal{D}'\}$. Thus $\mathcal{D}^*$ and $\mathcal{D}'$ are the **exact two** global energy maximisers at $q = 2$ (formally proved in `ICG_P2Q3.sharpness_q_eq_2_global_max`).

---

## 6. Lean 4 Formal Verification

The entire proof — from first-principles arithmetic (primes, divisors, Euler's totient $\varphi$, Möbius function $\mu$, Ramanujan sum $c(j, m)$ and its unique divisor-sum characterization $\sum_{d \mid m} c(j, d) = m \cdot \mathbf{1}_{m \mid j}$, gcd-class multiplicities, and direct spectral energy $\sum_{j=0}^{n-1} |\sum_{d \in \mathcal{D}} c(j, n/d)|$) through Roldán's Theorems 1.1 and 1.2, Conjecture 1.3 (both verbatim and strengthened to $p \ge 2, q \ge 3$), and the exact global-maximality and two-maximiser classification at $q = 2$ — is formally verified in [lean/Proof.lean](lean/Proof.lean) using pure Lean 4.36.0 with **zero external dependencies**, **zero `sorry`**, and **zero `native_decide`**.
