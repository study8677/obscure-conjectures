# Complete Proof of Mikhail Kurkov's Conjecture for OEIS A278528

## 1. Problem Statement

Let the **Flavius Josephus sieve** (OEIS [A000960](https://oeis.org/A000960)) start with the positive integers $S_0 = (1, 2, 3, \dots)$. For each round $r = 1, 2, 3, \dots$, form $S_r$ by deleting every $(r+1)$-st remaining element from $S_{r-1}$ (that is, every element whose $1$-based position in $S_{r-1}$ is a multiple of $r+1$).

The sequence **OEIS [A278528](https://oeis.org/A278528)** is defined for $n \ge 1$ by
$$a(n) = \begin{cases} r & \text{if } n \text{ is removed in round } r \ge 1, \\ 0 & \text{if } n \text{ is never removed (i.e., } n \in \mathrm{A000960}\text{).} \end{cases}$$

On May 19, 2025, Mikhail Kurkov posted the following conjecture on OEIS A278528:

> **Conjecture (Mikhail Kurkov, May 19, 2025).**
> Start with $A_0 = n$, $B_0 = n - 1$, $C_0 = 0$, $m = 0$. Until $A = B$, consecutively apply:
> $$m \leftarrow m + 1, \qquad C \leftarrow A - B, \qquad A \leftarrow |A - m - (A \bmod m)|, \qquad B \leftarrow |B - m - (B \bmod m)|.$$
> Then the loop terminates and $a(n) = [C > 0] \cdot C$.

Here we prove a **stronger signed classification theorem** that settles Kurkov's conjecture in full, determines the exact stopping time, and reveals that negative final values of $C$ encode the exact $1$-based rank of every survivor in OEIS A000960.

---

## 2. Main Theorem

**Theorem 1 (Strong Signed Classification & Exact Stopping Time).**
For every integer $n \ge 1$, Kurkov's iteration terminates after a unique finite number of steps $T \ge 2$ (meaning $A_t \ne B_t$ for all $0 \le t < T$, and $A_T = B_T$), with $A_t, B_t \ge 0$ for all $t \ge 0$, and:

1. **Eliminated case:** If $n$ is removed in round $r \ge 1$ of the Flavius sieve, then
   $$T = r + 1, \qquad C_T = +r, \qquad [C_T > 0] \cdot C_T = r = a(n).$$
2. **Survivor case:** If $n$ is never removed and is the $k$-th surviving term of OEIS A000960 ($k \ge 1$), then
   $$T = k + 1, \qquad C_T = -k, \qquad [C_T > 0] \cdot C_T = 0 = a(n).$$

In particular, Kurkov's conjecture $a(n) = [C_T > 0] \cdot C_T$ holds for all $n \ge 1$, and moreover $T = |C_T| + 1$ for every $n \ge 1$.

---

## 3. Forward Position Recurrence for the Flavius Sieve

**Lemma 1 (Position Tracking).**
Fix $n \ge 1$ and any finite prefix length $N \ge n$. Define the sequence of $1$-based positions $x_1, x_2, \dots$ inductively by $x_1 = n$, and while $x_r > r$ and $(r + 1) \nmid x_r$,
$$x_{r+1} = x_r - \left\lfloor \frac{x_r}{r + 1} \right\rfloor.$$
Then:
1. For every round $r \ge 1$ reached by the tracker (i.e., before $n$ is eliminated and before the tracker stops at $x_{r'} \le r'$ for some $r' < r$), the element $n$ sits at $1$-based position $x_r$ in $S_{r-1}$, and $x_r \ge r$.
2. If $(r + 1) \mid x_r$ at a tracked round $r$, then $n$ is removed in round $r$.
3. If $x_r > r$ and $(r + 1) \nmid x_r$ at a tracked round $r$, then $n$ survives round $r$, its new $1$-based position in $S_r$ is $x_{r+1} = x_r - \lfloor x_r / (r + 1) \rfloor$, and $x_{r+1} \ge r + 1$.
4. If $x_r \le r$ at a tracked round $r$, then in fact $x_r = r$ (and the tracker stops at round $r$); for every subsequent round $j \ge r$, we have $r < j + 1$, so $n$ is never removed and permanently occupies $1$-based position $r$ in $S_{j}$ for all $j \ge r - 1$ (i.e., $n$ is the $r$-th term of OEIS A000960).
5. The tracker always terminates because at each continuing step ($x_r > r$ and $(r + 1) \nmid x_r$), we have $\lfloor x_r / (r + 1) \rfloor \ge 1$, hence $x_{r+1} - (r + 1) \le (x_r - r) - 2 < x_r - r$.

*Proof.*
For (1)–(3): initially $n$ is at $1$-based position $x_1 = n \ge 1$ in $S_0 = (1, 2, \dots, N)$. Suppose the tracker reaches round $r$ with $n$ at $1$-based position $x_r \ge r$ in $S_{r-1}$. Round $r$ removes every element whose $1$-based position is divisible by $r + 1$. Thus $n$ is removed in round $r$ if and only if $(r + 1) \mid x_r$. Otherwise, the number of removed elements strictly preceding $n$ is the number of multiples of $r + 1$ in $\{1, \dots, x_r - 1\}$, namely $\lfloor (x_r - 1)/(r + 1) \rfloor$. Since $(r + 1) \nmid x_r$, we have $\lfloor (x_r - 1)/(r + 1) \rfloor = \lfloor x_r / (r + 1) \rfloor$, so $n$'s new $1$-based position in $S_r$ is $x_r - \lfloor x_r / (r + 1) \rfloor$. In particular, when $x_r > r$ and $(r + 1) \nmid x_r$, the tracker continues to round $r + 1$ with $x_{r+1} = x_r - \lfloor x_r / (r + 1) \rfloor$.

To verify the lower bound $x_{r+1} \ge r + 1$ when $x_r > r$ and $(r + 1) \nmid x_r$: write $x_r = q(r + 1) + t$ with $q = \lfloor x_r / (r + 1) \rfloor \ge 1$ and $1 \le t \le r$. Then
$$x_{r+1} = x_r - q = q r + t \ge 1 \cdot r + 1 = r + 1.$$
By induction, $x_r \ge r$ holds for every round $r$ reached by the tracker, so stopping with $x_r \le r$ implies $x_r = r$. For any subsequent round $j \ge r$, the permanent position $r$ satisfies $r < j + 1$, so $(j + 1) \nmid r$ and $\lfloor r / (j + 1) \rfloor = 0$; hence $n$ remains permanently at $1$-based position $r$ in $S_j$ for all $j \ge r - 1$. $\blacksquare$

---

## 4. Exact Algebraic Form of Kurkov's Map

First observe that starting from $A_0 = n \ge 1$ and $B_0 = n - 1 \ge 0$, every update sets $A_m, B_m$ to an absolute value, so $A_t, B_t \ge 0$ for all $t \ge 0$. Hence at every step $m \ge 1$, the remainder $z \bmod m$ is unambiguously the standard nonnegative remainder in $\{0, 1, \dots, m - 1\}$.

**Lemma 2 (Evaluation of the Step Map).**
For every integer $z \ge 0$ and $k \ge 1$, define $f_k(z) = |z - k - (z \bmod k)|$. Then
$$f_k(z) = \begin{cases} k & \text{if } 0 \le z < k, \\ k \cdot \left(\left\lfloor \dfrac{z}{k} \right\rfloor - 1\right) & \text{if } z \ge k. \end{cases}$$

*Proof.*
Write $z = k q + r$ with $q = \lfloor z / k \rfloor \ge 0$ and $r = z \bmod k \in \{0, \dots, k - 1\}$. Then
$$z - k - (z \bmod k) = k q + r - k - r = k(q - 1).$$
If $z < k$, then $q = 0$, so $|k(q - 1)| = |-k| = k$. If $z \ge k$, then $q \ge 1$, so $k(q - 1) \ge 0$ and $|k(q - 1)| = k(q - 1)$. $\blacksquare$

---

## 5. The Core Euclidean Decomposition and Invariant Proof

The heart of the proof is the exact invariant connecting Kurkov's state $(A_m, B_m)$ after step $m \ge 1$ to the Flavius sieve position $x_m$:
$$\mathcal{I}(m): \qquad A_m = m(x_m - m), \qquad B_m = m(x_m - m - 1) \qquad (\text{whenever } x_m > m).$$

### Lemma 3 (Euclidean Division of $A_m$ and $B_m$ by $m + 1$)
Let $m \ge 1$ and $x > m$. Write $x = q(m + 1) + r$ with $q = \lfloor x / (m + 1) \rfloor \ge 1$ and $0 \le r \le m$, and set $y = x - q = m q + r$. Then $y \ge m$, and:

1. **Decomposition of $A_m$:**
   $$m(x - m) = (y - m)(m + 1) + (m - r), \qquad 0 \le m - r < m + 1.$$
   In particular, $\lfloor m(x - m) / (m + 1) \rfloor = y - m$.
2. **Decomposition of $B_m$ when $r = 0$:**
   $$m(x - m - 1) = (y - m)(m + 1).$$
   In particular, $\lfloor m(x - m - 1) / (m + 1) \rfloor = y - m$.
3. **Decomposition of $B_m$ when $1 \le r \le m$:** we have $y = mq + r \ge m + 1$, and
   $$m(x - m - 1) = (y - (m + 1))(m + 1) + (m + 1 - r), \qquad 1 \le m + 1 - r \le m < m + 1.$$
   In particular, $\lfloor m(x - m - 1) / (m + 1) \rfloor = y - (m + 1)$.

*Proof.*
Compute directly using $y = mq + r$ and $x = (m + 1)q + r$:
$$y(m + 1) = (mq + r)(m + 1) = m\big((m + 1)q + r\big) + r = m x + r.$$
Subtracting $m(m + 1) = m^2 + m$ from both sides yields
$$(y - m)(m + 1) = m(x - m) - (m - r),$$
which rearranges to (1). Since $q \ge 1$, $y = mq + r \ge m$, and $0 \le m - r \le m < m + 1$.

Next, $m(x - m - 1) = m(x - m) - m = (y - m)(m + 1) - r$.
- When $r = 0$, this immediately gives (2).
- When $1 \le r \le m$, we have $y = mq + r \ge m + 1$, so rewriting $(y - m)(m + 1) - r = (y - m - 1)(m + 1) + (m + 1 - r)$ yields (3), with $1 \le m + 1 - r \le m < m + 1$. $\blacksquare$

### Proof of Theorem 1

**Step 0 (Base case $n = 1$ and $m = 1$ for $n \ge 2$).**
Initially $A_0 = n \ne n - 1 = B_0$, so the loop always executes step $m = 1$:
- $C_1 = A_0 - B_0 = 1$,
- $A_1 = f_1(n) = n - 1$ (since $n \ge 1$),
- $B_1 = f_1(n - 1)$.

If $n = 1$, then $x_1 = 1$, so $n = 1$ is the $1$-st survivor of A000960 ($k = 1$). Here $A_1 = 0$ and $B_1 = f_1(0) = 1$. Since $A_1 \ne B_1$, step $m = 2$ executes:
$$C_2 = 0 - 1 = -1, \qquad A_2 = f_2(0) = 2, \qquad B_2 = f_2(1) = 2.$$
Thus $A_2 = B_2$, so the loop halts at exact step $T = 2 = 1 + 1$ with $C_2 = -1$ and $[C_2 > 0] \cdot C_2 = 0 = a(1)$.

If $n \ge 2$, then $x_1 = n > 1$ and $n - 1 \ge 1$, so $B_1 = f_1(n - 1) = n - 2$. Thus
$$A_1 = 1 \cdot (x_1 - 1), \qquad B_1 = 1 \cdot (x_1 - 2),$$
establishing the invariant $\mathcal{I}(1)$.

**Step 1 (Inductive transition $m \to m + 1$ from $\mathcal{I}(m)$).**
Assume that after step $m \ge 1$, we have $x_m > m$ and $\mathcal{I}(m)$ holds:
$$A_m = m(x_m - m), \qquad B_m = m(x_m - m - 1).$$
Notice that $A_m - B_m = m \ge 1$, so $A_m \ne B_m$ and the loop executes step $m + 1$, setting $C_{m+1} = A_m - B_m = m$, $A_{m+1} = f_{m+1}(A_m)$, and $B_{m+1} = f_{m+1}(B_m)$.

Write $x_m = q(m + 1) + r$ with $q \ge 1$, $0 \le r \le m$, and $y = x_m - q$. There are two cases:

- **Case 1: $r = 0$ (i.e., $(m + 1) \mid x_m$, so $n$ is eliminated in round $m$).**
  By Lemma 3(1)–(2),
  $$A_m = (y - m)(m + 1) + m, \qquad B_m = (y - m)(m + 1),$$
  with $y - m = m(q - 1) \ge 0$.
  - If $y = m$ (i.e. $q = 1$), then $A_m = m < m + 1$ and $B_m = 0 < m + 1$, so by Lemma 2, $A_{m+1} = m + 1 = B_{m+1}$.
  - If $y > m$ (i.e. $q \ge 2$), then $y - m \ge 1$, so both $A_m \ge m + 1$ and $B_m \ge m + 1$, and both have quotient $y - m$ upon division by $m + 1$. By Lemma 2,
    $$A_{m+1} = (m + 1)(y - m - 1) = B_{m+1}.$$
  In both subcases, $A_{m+1} = B_{m+1}$ holds immediately after step $m + 1$. Thus the loop halts at exact step $T = m + 1$ with $C_T = +m$ and $[C_T > 0] \cdot C_T = m = a(n)$.

- **Case 2: $1 \le r \le m$ (i.e., $(m + 1) \nmid x_m$, so $n$ survives round $m$ and $x_{m+1} = y \ge m + 1$).**
  By Lemma 3(1), $A_m = (x_{m+1} - m)(m + 1) + (m - r)$ with $x_{m+1} - m \ge 1$, so $A_m \ge m + 1$ and Lemma 2 gives
  $$A_{m+1} = (m + 1)\big((x_{m+1} - m) - 1\big) = (m + 1)\big(x_{m+1} - (m + 1)\big).$$
  By Lemma 3(3), $B_m = (x_{m+1} - (m + 1))(m + 1) + (m + 1 - r)$ with $1 \le m + 1 - r \le m$.
  - **Subcase 2a: $x_{m+1} = m + 1$ (so $n$ survives forever as the $(m+1)$-st term of A000960).**
    Then $A_{m+1} = 0$, while $B_m = m + 1 - r < m + 1$, so Lemma 2 gives $B_{m+1} = m + 1$.
    Since $A_{m+1} = 0 \ne m + 1 = B_{m+1}$, the loop executes one more step, $m + 2$:
    $$C_{m+2} = 0 - (m + 1) = -(m + 1), \qquad A_{m+2} = f_{m+2}(0) = m + 2, \qquad B_{m+2} = f_{m+2}(m + 1) = m + 2.$$
    Now $A_{m+2} = B_{m+2}$, so the loop halts at exact step $T = (m + 1) + 1$ with $C_T = -(m + 1)$ and $[C_T > 0] \cdot C_T = 0 = a(n)$.
  - **Subcase 2b: $x_{m+1} > m + 1$.**
    Then $x_{m+1} - (m + 1) \ge 1$, so $B_m \ge m + 1$, and Lemma 2 gives
    $$B_{m+1} = (m + 1)\big(x_{m+1} - (m + 1) - 1\big).$$
    Together with $A_{m+1} = (m + 1)(x_{m+1} - (m + 1))$, this is precisely $\mathcal{I}(m + 1)$, and by Lemma 1(5) the measure $x_m - m$ strictly decreases, guaranteeing termination. $\blacksquare$

---

## 6. Correspondence with the Lean 4 Formalization

Every step above is formally verified in standalone pure Lean 4 in [lean/OEISA278528.lean](lean/OEISA278528.lean) with zero `sorry`, zero `native_decide`, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Mathematical Result | Lean 4 Theorem in `lean/OEISA278528.lean` |
|---|---|
| Lemma 1 (Literal list-sieve position tracking) | `OEISA278528.flaviusClassify_spec` |
| Nonnegativity of all states $A_t, B_t \ge 0$ | `OEISA278528.kurkovIter_nonneg` |
| Lemma 2 ($f_k(z)$ evaluation) | `OEISA278528.kurkovMap_nat` |
| Lemma 3 (Euclidean decompositions of $A_m, B_m$) | `OEISA278528.decomp_A`, `decomp_B_elim`, `decomp_B_survive` |
| Core invariant induction $\mathcal{I}(m)$ | `OEISA278528.kurkov_invariant` |
| Theorem 1 (Signed classification & exact stopping time) | `OEISA278528.kurkov_full_classification`, `kurkov_conjecture_A278528` |
| End-to-end theorem against literal `flaviusList` sieve | `OEISA278528.kurkov_vs_literal_flavius_sieve` |
