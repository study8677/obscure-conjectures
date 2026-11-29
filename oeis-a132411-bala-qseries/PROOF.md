# Proof of Peter Bala's Sparse $q$-Series Identity (OEIS A132411)

## 1. Problem Statement and Precision Clarification

In **OEIS [A132411](https://oeis.org/A132411)** (defined by $a(0) = 0$, $a(1) = 1$, and $a(n) = n^2 - 1$ for $n \ge 2$, giving $0, 1, 3, 8, 15, 24, 35, 48, \dots$), Peter Bala (May 10, 2025) posted the following open conjecture:

> **Conjecture (Peter Bala, May 10, 2025):** The sequence terms are the exponents in the expansion of the $q$-series
> $$F(q) := \sum_{n=0}^{\infty} q^{2n} \prod_{k=2n+2}^{\infty} \bigl(1 - (-q)^k\bigr) = 1 + q^3 + q^8 + q^{15} + q^{24} + \cdots.$$

### Main Theorem (Exact Formal Power Series Identity)

**Theorem 1.** As an exact identity in the formal power series ring $\mathbb{Z}[[q]]$,
$$F(q) = \sum_{n=0}^{\infty} q^{2n} \prod_{k=2n+2}^{\infty} \bigl(1 - (-q)^k\bigr) = \sum_{m=1}^{\infty} q^{m^2 - 1} = 1 + q^3 + q^8 + q^{15} + q^{24} + \cdots.$$
Equivalently, for every integer $N \ge 0$,
$$[q^N]\, F(q) = \begin{cases} 1 & \text{if } \exists\, m \ge 1,\; N = m^2 - 1, \\ 0 & \text{otherwise.} \end{cases}$$

**Remark on the prose wording in OEIS A132411 ($q^1$ term):**
Note that $a(1) = 1$ is a valid term of OEIS A132411 itself (corresponding to $(X, Y) = (1, 0)$ in A132411's defining equation). However, the exact coefficient of $q^1$ in $F(q)$ is
$$[q^1]\, F(q) = [q^1] \prod_{k=2}^{\infty} \bigl(1 - (-q)^k\bigr) = 0 \neq 1.$$
This matches Bala's own displayed right-hand side $1 + q^3 + q^8 + q^{15} + q^{24} + \cdots$, where $q^1$ does not appear. Thus the minor slip is specifically in Bala's prose equating the full sequence A132411 with the exponent set of $F(q)$; the actual exponents of $F(q)$ are precisely $\{m^2 - 1 : m \ge 1\} = \mathrm{A005563} = \mathrm{A132411} \setminus \{1\}$. Both the exact identity and $[q^1]\, F(q) = 0$ are formally verified in [`lean/Proof.lean`](lean/Proof.lean).

---

## 2. Conceptual Proof (5-Line $q$-Series Derivation)

Substitute $t = -q$ and multiply by $t$. Since $(-q)^{2n} = t^{2n}$, we consider
$$S(t) := t F(-t) = \sum_{n=0}^{\infty} t^{2n+1} \prod_{k=2n+2}^{\infty} (1 - t^k) \in \mathbb{Z}[[t]].$$
Using the $q$-Pochhammer notation $(a; t)_m = \prod_{j=0}^{m-1} (1 - a t^j)$ and $(a; t)_\infty = \prod_{j=0}^{\infty} (1 - a t^j)$:

1. **Factor out $(t; t)_\infty$:**
   $$S(t) = (t; t)_\infty \sum_{n=0}^{\infty} \frac{t^{2n+1}}{(t; t)_{2n+1}}.$$

2. **Apply Euler's $q$-exponential identity** $\sum_{m=0}^{\infty} \frac{z^m}{(t; t)_m} = \frac{1}{(z; t)_\infty}$ at $z = t$ and $z = -t$:
   $$\sum_{n=0}^{\infty} \frac{t^{2n+1}}{(t; t)_{2n+1}} = \frac{1}{2} \left( \sum_{m=0}^{\infty} \frac{t^m}{(t; t)_m} - \sum_{m=0}^{\infty} \frac{(-t)^m}{(t; t)_m} \right) = \frac{1}{2} \left( \frac{1}{(t; t)_\infty} - \frac{1}{(-t; t)_\infty} \right).$$

3. **Multiply by $(t; t)_\infty$:**
   $$S(t) = \frac{1}{2} \left( 1 - \frac{(t; t)_\infty}{(-t; t)_\infty} \right).$$

4. **Apply Gauss's theta identity** (a specialization of the Jacobi Triple Product):
   $$\frac{(t; t)_\infty}{(-t; t)_\infty} = \prod_{k=1}^{\infty} \frac{1 - t^k}{1 + t^k} = \sum_{m=-\infty}^{\infty} (-1)^m t^{m^2} = 1 + 2 \sum_{m=1}^{\infty} (-1)^m t^{m^2}.$$
   Hence
   $$S(t) = \sum_{m=1}^{\infty} (-1)^{m-1} t^{m^2}. \tag{$\star$}$$

5. **Divide by $t$ and substitute $t = -q$:**
   $$F(q) = \frac{S(-q)}{-q} = \sum_{m=1}^{\infty} (-1)^{m-1} (-q)^{m^2 - 1} = \sum_{m=1}^{\infty} (-1)^{m(m+1) - 2} q^{m^2 - 1} = \sum_{m=1}^{\infty} q^{m^2 - 1},$$
   because $m(m+1)$ is even for every integer $m \ge 1$. $\blacksquare$

---

## 3. Completely Elementary, Denominator-Free Proof (Formalized in Lean 4)

To make the proof completely self-contained and formally verifiable in pure Lean 4 without Mathlib, infinite convergence, or division in $\mathbb{Z}[[t]]$, we replace every step above by an exact polynomial identity or congruence modulo $t^{2M+1}$ in $\mathbb{Z}[[t]]$.

For $K \ge 0$, define
$$P_K^-(t) := \prod_{k=1}^{K} (1 - t^k), \qquad P_K^+(t) := \prod_{k=1}^{K} (1 + t^k),$$
and for $M \ge 1$, define
$$S_M(t) := \sum_{n=0}^{M-1} t^{2n+1} \prod_{k=2n+2}^{2M} (1 - t^k).$$

### Lemma 1 (Finite Euler Telescoping and $q$-Difference Congruence)

For $K \ge 0$ and any $z \in \mathbb{Z}[[t]]$, define
$$A_K(z) := \sum_{m=0}^{K} z^m \prod_{k=m+1}^{K} (1 - t^k).$$
It satisfies the recurrence $A_0(z) = 1$ and $A_{K+1}(z) = (1 - t^{K+1}) A_K(z) + z^{K+1}$.

1. **Telescoping (`A_at_X`):** $A_K(t) = 1$ for all $K \ge 0$.
   *Proof.* Base $A_0(t) = 1$. Step: $A_{K+1}(t) = (1 - t^{K+1}) \cdot 1 + t^{K+1} = 1$.

2. **Finite $q$-difference equation (`one_sub_mul_A`):** For all $K \ge 0$ and $z \in \mathbb{Z}[[t]]$,
   $$(1 - z) A_K(z) = A_K(z t) - z^{K+1}.$$
   *Proof.* Base $K = 0$: $(1 - z) \cdot 1 = 1 - z$. Step $K \to K+1$:
   $$\begin{aligned}
   (1 - z) A_{K+1}(z) &= (1 - t^{K+1})(1 - z) A_K(z) + (1 - z) z^{K+1} \\
   &= (1 - t^{K+1})\bigl(A_K(zt) - z^{K+1}\bigr) + z^{K+1} - z^{K+2} \\
   &= (1 - t^{K+1}) A_K(zt) + (zt)^{K+1} - z^{K+2} = A_{K+1}(zt) - z^{K+2}.
   \end{aligned}$$

3. **Iterated congruence (`PPlus_mul_A_negX_eqMod`):**
   Setting $z = -t^{j+1}$ for $j = 0, \dots, K-1$ yields
   $$(1 + t^{j+1}) A_K(-t^{j+1}) = A_K(-t^{j+2}) - (-t^{j+1})^{K+1} \equiv A_K(-t^{j+2}) \pmod{t^{K+1}},$$
   since $(j+1)(K+1) \ge K+1$. Inducting over $r = 0, \dots, K$ gives
   $$P_K^+(t) A_K(-t) \equiv A_K(-t^{K+1}) = P_K^-(t) + \sum_{m=1}^{K} (-t^{K+1})^m \prod_{k=m+1}^{K}(1 - t^k) \equiv P_K^-(t) \pmod{t^{K+1}}.$$

4. **Odd-part extraction (`euler_S_congr`):**
   At $K = 2M$, $A_{2M}(t) - A_{2M}(-t) = 2 S_M(t)$ since even powers cancel and odd powers double. Since $A_{2M}(t) = 1$, multiplying by $P_{2M}^+(t)$ gives
   $$P_{2M}^+(t) \cdot \bigl(2 S_M(t)\bigr) \equiv P_{2M}^+(t) - P_{2M}^-(t) \pmod{t^{2M+1}}. \tag{1}$$

### Lemma 2 (Homogeneous $q$-Binomial Theorem and Denominator-Free Product Formula)

For any $q \in \mathbb{Z}[[t]]$, define the Gaussian binomial polynomials $G_q(n, r) \in \mathbb{Z}[[t]]$ recursively by
$$G_q(n, 0) = 1, \qquad G_q(0, r+1) = 0, \qquad G_q(n+1, r+1) = q^{r+1} G_q(n, r+1) + G_q(n, r).$$

1. **Homogeneous $q$-binomial theorem (`q_binom_hom`):** For all $n \ge 0$ and $q, u, v \in \mathbb{Z}[[t]]$,
   $$\prod_{j=0}^{n-1} (u + v q^j) = \sum_{r=0}^{n} G_q(n, r)\, q^{\binom{r}{2}}\, u^{n-r} v^r.$$
   *Proof.* Induction on $n$, peeling the $j=0$ factor $(u + v)$ and applying the induction hypothesis to $(u, vq)$.

2. **Denominator-free product formula (`q_binom_prod`):** With $(q; q)_k := \prod_{j=1}^k (1 - q^j)$, for all $0 \le r \le n$,
   $$(q; q)_r (q; q)_{n-r}\, G_q(n, r) = (q; q)_n.$$
   *Proof.* Induction on $n$, using $q^{k+1}(1 - q^{m-k}) + (1 - q^{k+1}) = 1 - q^{m+1}$ for $0 < r = k+1 \le m$.

### Lemma 3 (Finite Jacobi / Gauss Congruence)

Fix $M \ge 1$. Instantiate Lemma 2(1) at $n = 2M$, $q = t^2$, $u = t^{2M-1}$, $v = -1$:
- **LHS:** Splitting $0 \le j < M$ and $M \le j < 2M$ gives
  $$\prod_{j=0}^{2M-1} (t^{2M-1} - t^{2j}) = (-1)^M t^{3M^2 - 2M} \left(\prod_{k=1}^{M} (1 - t^{2k-1})\right)^2.$$
- **RHS:** Since $2\binom{r}{2} + (2M-1)(2M-r) = (3M^2 - 2M) + (r - M)^2$, canceling $(-1)^M t^{3M^2 - 2M}$ yields the exact identity (`jacobi_finite_exact`)
  $$\left(\prod_{k=1}^{M} (1 - t^{2k-1})\right)^2 = \sum_{r=0}^{2M} (-1)^{|r-M|} t^{(r-M)^2} G_{t^2}(2M, r).$$

Now multiply both sides by $\prod_{j=1}^{M} (1 - t^{2j}) = (t^2; t^2)_M$. For each $0 \le r \le 2M$, set $k = |r - M| \le M$. Since $\{r, 2M - r\} = \{M - k, M + k\}$, Lemma 2(2) and unit cancellation of $(t^2; t^2)_{M-k} (t^2; t^2)_{M+k}$ (constant term $1$) yield (`prodEven_mul_G`)
$$(t^2; t^2)_M\, G_{t^2}(2M, r) = \left(\prod_{j=M-k+1}^{M} (1 - t^{2j})\right)\left(\prod_{j=M+k+1}^{2M} (1 - t^{2j})\right) \equiv 1 \pmod{t^{2(M-k+1)}}.$$
Multiplying by $(-1)^k t^{k^2}$ shifts the congruence modulus to
$$k^2 + 2(M - k + 1) = (k - 1)^2 + 2M + 1 \ge 2M + 1.$$
Summing over $r = 0, \dots, 2M$ gives (`jacobi_congr`)
$$\prod_{j=1}^{M} (1 - t^{2j}) (1 - t^{2j-1})^2 \equiv \sum_{r=0}^{2M} (-1)^{|r-M|} t^{(r-M)^2} = 1 + 2\sum_{m=1}^{M} (-1)^m t^{m^2} \pmod{t^{2M+1}}. \tag{2}$$

### Lemma 4 (Euler's Finite Distinct-Odd Identity and Cancellation)

Since $P_{2M}^+(t) P_{2M}^-(t) = \prod_{k=1}^{2M} (1 - t^{2k})$ and $P_{2M}^-(t) = \left(\prod_{j=1}^M (1 - t^{2j-1})\right)\left(\prod_{j=1}^M (1 - t^{2j})\right)$, canceling the unit $\prod_{j=1}^M (1 - t^{2j})$ gives (`euler_distinct_odd_finite`)
$$P_{2M}^+(t) \prod_{j=1}^{M} (1 - t^{2j-1}) = \prod_{j=M+1}^{2M} (1 - t^{2j}) \equiv 1 \pmod{t^{2M+1}}.$$
Multiplying (2) by $P_{2M}^+(t)$ therefore yields the finite Gauss congruence (`gauss_congr`):
$$P_{2M}^+(t) \left(1 + 2\sum_{m=1}^{M} (-1)^m t^{m^2}\right) \equiv P_{2M}^-(t) \pmod{t^{2M+1}}. \tag{3}$$

Substituting (3) into (1):
$$P_{2M}^+(t) \cdot \bigl(2 S_M(t)\bigr) \equiv P_{2M}^+(t) \cdot \left(2 \sum_{m=1}^{M} (-1)^{m-1} t^{m^2}\right) \pmod{t^{2M+1}}.$$
Since $P_{2M}^+(0) = 1$ (unit modulo $t^{2M+1}$) and $\mathbb{Z}$ has no $2$-torsion, canceling $P_{2M}^+(t)$ and $2$ yields (`fine_congr`)
$$S_M(t) \equiv \sum_{m=1}^{M} (-1)^{m-1} t^{m^2} \pmod{t^{2M+1}}. \tag{4}$$

### Proof of Theorem 1

Fix any $N \in \mathbb{N}$ and any truncation cutoffs $L, U \in \mathbb{N}$ with $N \le 2L$ and $N \le U$.
1. Any factor $1 - (-q)^k$ with $k > N$ is $\equiv 1 \pmod{q^{N+1}}$, and any outer summand $q^{2n} \cdots$ with $2n > N$ vanishes at degree $N$. Thus (`balaSeries_stabilizes`)
   $$[q^N]\, F_{L, U}(q) = [q^N]\, F_{N, 2(N+1)}(q).$$
2. Applying the ring endomorphism $t \mapsto -t$ (`alt`) and shifting by $t$ (`balaSeries_eq_alt_S`) gives
   $$[q^N]\, F_{N, 2(N+1)}(q) = (-1)^N [t^{N+1}]\, S_{N+1}(t).$$
3. Applying (4) with $M = N + 1 \ge 1$ (so $N + 1 < 2M + 1$):
   - If $N = m^2 - 1$ for some $m \ge 1$, then $N + 1 = m^2$ with $m \le m^2 = N + 1 = M$, so $[t^{N+1}]\, S_{N+1}(t) = (-1)^{m-1}$, and
     $$[q^N]\, F_{L, U}(q) = (-1)^{m^2 - 1} (-1)^{m - 1} = (-1)^{m(m+1) - 2} = 1.$$
   - Otherwise, $N + 1$ is not a positive perfect square, so $[t^{N+1}]\, S_{N+1}(t) = 0$ and $[q^N]\, F_{L, U}(q) = 0$. $\blacksquare$

---

## 4. Combinatorial Interpretation and Connection to Nathan Fine's Theorem

Multiplying Bala's identity by $q$ yields
$$q F(q) = \sum_{n=0}^{\infty} q^{2n+1} \prod_{k=2n+2}^{\infty} \bigl(1 - (-1)^k q^k\bigr) = \sum_{m=1}^{\infty} q^{m^2}.$$
In the expansion of the left-hand side:
- The factor $q^{2n+1}$ selects an **odd smallest part** $2n + 1$.
- Each subsequent factor $1 - (-1)^k q^k$ equals $1 + q^k$ when $k$ is odd and $1 - q^k$ when $k$ is even.

Therefore, $[q^N]\, (q F(q))$ counts partitions $\lambda \in \mathcal{D}_{\mathrm{odd}}(N)$ of $N$ into **distinct positive parts with odd smallest part**, weighted by $(-1)^{e(\lambda)}$ where $e(\lambda)$ is the number of even parts of $\lambda$:
$$\sum_{\lambda \in \mathcal{D}_{\mathrm{odd}}(N)} (-1)^{e(\lambda)} = \begin{cases} 1 & \text{if } N = m^2 \text{ for some } m \ge 1, \\ 0 & \text{otherwise.} \end{cases}$$
This signed partition identity follows directly from our formal power series identity $q F(q) = \sum_{m=1}^{\infty} q^{m^2}$ (equivalently ($\star$), formalized at the $q$-series level by `fine_coeff_square` and `fine_coeff_non_square` in [`lean/Proof.lean`](lean/Proof.lean)). Reducing modulo $2$ immediately yields **Nathan Fine's classic parity theorem** (N. J. Fine, *Some new results on partitions*, Proc. Natl. Acad. Sci. USA **34** (1948), 616–618; see also N. J. Fine, *Basic Hypergeometric Series and Applications*, AMS, 1988): the number $|\mathcal{D}_{\mathrm{odd}}(N)|$ of partitions of $N$ into distinct parts with odd smallest part is **odd if and only if $N$ is a square**.

---

## 5. Formal Verification Summary

All formal power series theorems are verified in standalone pure Lean 4 (`Lean 4.36.0`, zero Mathlib, zero `sorry`, zero `native_decide`) in [`lean/Proof.lean`](lean/Proof.lean):

| Mathematical Result | Lean 4 Declaration | Axioms |
| :--- | :--- | :--- |
| Cutoffs independence of $[q^N]\, F(q)$ | `OEISA132411.balaSeries_stabilizes` | `[propext, Quot.sound]` |
| $[q^{m^2-1}]\, F(q) = 1$ for all $m \ge 1$ | `OEISA132411.bala_coeff_square_minus_one` | `[propext, Classical.choice, Quot.sound]` |
| $[q^N]\, F(q) = 0$ for all $N \neq m^2 - 1$ | `OEISA132411.bala_coeff_non_square_minus_one` | `[propext, Classical.choice, Quot.sound]` |
| $[q^1]\, F(q) = 0$ ($a(1)=1 \in \mathrm{A132411}$ absent from $F(q)$) | `OEISA132411.bala_coeff_one_is_zero` | `[propext, Classical.choice, Quot.sound]` |
| Complete iff characterization for all $N \in \mathbb{N}$ | `OEISA132411.bala_a132411_characterization` | `[propext, Classical.choice, Quot.sound]` |
| Auxiliary $q$-series identity ($\star$) (implies Fine's parity theorem) | `OEISA132411.fine_coeff_square`, `fine_coeff_non_square` | `[propext, Classical.choice, Quot.sound]` |
