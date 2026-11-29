# Proof of the OEIS A033955 Conjecture (Alonso del Arte, 2026)

## 1. Statement of the Problem

Let $p_1 = 2, p_2 = 3, p_3 = 5, p_4 = 7, p_5 = 11, p_6 = 13, \dots$ denote the sequence of prime numbers. The OEIS sequence **[A033955](https://oeis.org/A033955)** is defined for every integer $n \ge 1$ by

$$a(n) = \sum_{k=1}^{n-1} \bigl(p_n \bmod p_k\bigr),$$

where $p_n \bmod p_k \in \{0, 1, \dots, p_k - 1\}$ is the remainder upon Euclidean division of $p_n$ by $p_k$. Its initial values are:

| $n$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $p_n$ | $2$ | $3$ | $5$ | $7$ | $11$ | $13$ | $17$ | $19$ | $23$ | $29$ |
| $a(n)$ | $0$ | $1$ | $3$ | $4$ | $8$ | $13$ | $18$ | $27$ | $29$ | $46$ |

**Conjecture (Alonso del Arte, OEIS A033955, Jul 27, 2026).**
*For all $n > 6$, we have $a(n) > p_n$. Consequently, $n = 6$ (where $a(6) = 13 = p_6$) is the unique positive integer with $a(n) = p_n$.*

---

## 2. Main Theorem and Proof Overview

We give a completely elementary, self-contained proof requiring no analytic number theory (no Prime Number Theorem, no logarithms, and no real analysis) and formally verify every step in standalone pure Lean 4 (`lean/OEISA033955.lean`).

**Theorem 1.** *For every prime $p \ge 17$,*

$$R(p) := \sum_{\substack{q < p \\ q\text{ prime}}} (p \bmod q) > p.$$

*In particular, $a(n) > p_n$ for all $n > 6$, and $a(n) = p_n$ (for $n \ge 1$) holds if and only if $n = 6$.*

### Proof Architecture

The proof splits into three explicit regimes for a prime $p \ge 17$:

1. **Direct small-prime check ($17 \le p \le 56$):** All 10 primes in $[17, 56]$ satisfy $R(p) > p$ by direct arithmetic.
2. **Exponential 4-prime witness ladder ($57 \le N \le 6401$):** Every integer $N \in [57, 6401]$ (prime or composite) lies in one of 14 contiguous intervals $[L_i, U_i]$, each accompanied by 4 explicit primes $q_1 < q_2 < q_3 < q_4$ satisfying $U_i < 2 q_1$, $q_4 < L_i$, and $q_1 + q_2 + q_3 + q_4 < 3 L_i$. This immediately yields $R(N) \ge \sum_{j=1}^4 (N - q_j) = 4N - \sum_{j=1}^4 q_j > N$.
3. **Large odd primes ($p = 2m + 1 \ge 6401$, so $m \ge 3200$):**
   - **Parity & distinctness reduction:** Every prime $q \in (m, 2m]$ is odd and satisfies $q < p < 2q$, so $p \bmod q = p - q$ are distinct positive even integers. If $r = \pi(2m) - \pi(m)$ is the number of primes in $(m, 2m]$, then
     $$R(p) \ge \sum_{\substack{m < q \le 2m \\ q\text{ prime}}} (p - q) \ge 2 + 4 + \dots + 2r = r(r+1).$$
   - **Erdős's 1932 central-binomial prime count bound:** Using only the elementary analysis of $\binom{2m}{m}$ and Erdős's primorial bound $\Theta(n) \le 4^{n-1}$ (the exact ingredients of Erdős's proof of Bertrand's postulate), we prove that for all $m \ge 5$,
     $$4^{m - \lfloor 2m/3 \rfloor} \le (2m + 1) \cdot (2m)^{\lfloor \sqrt{2m} \rfloor + r}.$$
   - **Pure-integer exponential contradiction:** Setting $s = \lfloor \sqrt{2m} \rfloor \ge 80$, we prove by elementary integer induction that $(s + 1)^{24s + 12} < 4^{s^2}$ for all $s \ge 80$. Raising Erdős's inequality to the 6th power forces $r > s$, i.e. $r \ge s + 1$, whence
     $$R(p) \ge r(r+1) \ge (s+1)(s+2) = (s+1)^2 + (s+1) > 2m + 1 = p.$$

---

## 3. Detailed Proof

### 3.1. Reduction to `remSum` and Parity Lower Bound

For any $n \ge 1$, the sequence $p_1 < p_2 < \dots < p_{n-1}$ enumerates all primes strictly less than $p_n$, so $a(n) = R(p_n)$.

**Lemma 1 (Modulus in the top half).** *For any integers $N, q$ with $q < N < 2q$, we have $N \bmod q = N - q$.*

*Proof.* Since $1 \cdot q < N < 2 \cdot q$, the quotient is $\lfloor N / q \rfloor = 1$, so $N \bmod q = N - 1 \cdot q = N - q$. $\square$

**Lemma 2 (Even-difference lower bound).** *Let $p = 2m + 1 \ge 5$ be an odd prime, and let $r = \pi(2m) - \pi(m)$ be the number of primes in $(m, 2m]$. Then*

$$R(p) \ge r(r + 1).$$

*Proof.* Let $m < q_1 < q_2 < \dots < q_r \le 2m$ be all primes in $(m, 2m]$. Since $m \ge 2$, every $q_i \ge 3$ is an odd prime. Moreover, $q_i \le 2m < p$ and $2 q_i \ge 2(m+1) = p + 1 > p$, so by Lemma 1, $p \bmod q_i = p - q_i$. Set $d_j = p - q_{r + 1 - j}$ for $1 \le j \le r$. Then $d_1 < d_2 < \dots < d_r$ are strictly increasing positive even integers (as differences of odd integers), so $d_j \ge 2j$ for every $1 \le j \le r$. Consequently,

$$R(p) \ge \sum_{i=1}^r (p \bmod q_i) = \sum_{j=1}^r d_j \ge \sum_{j=1}^r 2j = r(r + 1). \qquad \square$$

---

### 3.2. Small Primes ($17 \le p \le 56$) and 14-Interval 4-Prime Ladder ($57 \le N \le 6401$)

#### Direct Verification for $17 \le p \le 56$

| $p$ | $17$ | $19$ | $23$ | $29$ | $31$ | $37$ | $41$ | $43$ | $47$ | $53$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $R(p)$ | $18$ | $27$ | $29$ | $46$ | $56$ | $70$ | $74$ | $88$ | $98$ | $134$ |

In every case $R(p) > p$.

#### 4-Prime Witness Lemma

**Lemma 3 (4-prime interval certificate).** *Suppose $q_1 < q_2 < q_3 < q_4$ are four primes and $[L, U]$ is an integer interval such that $q_4 < L$, $U < 2 q_1$, and $q_1 + q_2 + q_3 + q_4 < 3 L$. Then for every integer $N \in [L, U]$, $R(N) > N$.*

*Proof.* For each $i \in \{1, 2, 3, 4\}$, we have $q_i \le q_4 < L \le N \le U < 2 q_1 \le 2 q_i$, so $N \bmod q_i = N - q_i$ by Lemma 1. Since $q_1, q_2, q_3, q_4$ are distinct primes $< N$,

$$R(N) \ge \sum_{i=1}^4 (N - q_i) = 4N - (q_1 + q_2 + q_3 + q_4) \ge N + 3L - (q_1 + q_2 + q_3 + q_4) > N. \qquad \square$$

The following 14 intervals seamlessly tile $[57, 6401]$:

| Interval $[L, U]$ | Certified primes $(q_1, q_2, q_3, q_4)$ | $\sum q_i$ | $3L$ | $2q_1$ |
| :---: | :---: | :---: | :---: | :---: |
| $[57, 73]$ | $(37, 41, 43, 47)$ | $168$ | $171$ | $74$ |
| $[74, 86]$ | $(47, 53, 59, 61)$ | $220$ | $222$ | $94$ |
| $[87, 116]$ | $(59, 61, 67, 71)$ | $258$ | $261$ | $118$ |
| $[117, 152]$ | $(79, 83, 89, 97)$ | $348$ | $351$ | $158$ |
| $[153, 206]$ | $(107, 109, 113, 127)$ | $456$ | $459$ | $214$ |
| $[207, 296]$ | $(149, 151, 157, 163)$ | $620$ | $621$ | $298$ |
| $[297, 416]$ | $(211, 223, 227, 229)$ | $890$ | $891$ | $422$ |
| $[417, 610]$ | $(307, 311, 313, 317)$ | $1248$ | $1251$ | $614$ |
| $[611, 890]$ | $(449, 457, 461, 463)$ | $1830$ | $1833$ | $898$ |
| $[891, 1307]$ | $(659, 661, 673, 677)$ | $2670$ | $2673$ | $1318$ |
| $[1308, 1936]$ | $(971, 977, 983, 991)$ | $3922$ | $3924$ | $1942$ |
| $[1937, 2878]$ | $(1447, 1451, 1453, 1459)$ | $5810$ | $5811$ | $2894$ |
| $[2879, 4283]$ | $(2143, 2153, 2161, 2179)$ | $8636$ | $8637$ | $4286$ |
| $[4284, 6401]$ | $(3203, 3209, 3217, 3221)$ | $12850$ | $12852$ | $6406$ |

Hence $R(N) > N$ for every integer $57 \le N \le 6401$.

---

### 3.3. Erdős's 1932 Elementary Prime Count Inequality

We recall the four classical ingredients from Erdős's 1932 proof of Bertrand's postulate, all proved purely in $\mathbb{N}$ in `lean/OEISA033955.lean`:

1. **Central binomial lower bound:** Since $\binom{2m}{k} \le \binom{2m}{m}$ for all $0 \le k \le 2m$ and $\sum_{k=0}^{2m} \binom{2m}{k} = 2^{2m} = 4^m$,
   $$4^m \le (2m + 1)\binom{2m}{m}.$$

2. **Primorial upper bound:** Define $\Theta(n) = \prod_{p \le n,\, p\text{ prime}} p$. We prove by strong induction on $n \ge 1$ that
   $$\Theta(n) \le 4^{n-1}.$$
   - Base cases: $\Theta(1) = 1 \le 4^0$, $\Theta(2) = 2 \le 4^1$.
   - Even $n \ge 4$: $n$ is composite, so $\Theta(n) = \Theta(n-1) \le 4^{n-2} \le 4^{n-1}$.
   - Odd $n = 2k + 1$ ($k \ge 1$): Every prime $p \in (k+1, 2k+1]$ divides $(2k+1)! = \binom{2k+1}{k} k! (k+1)!$ and is coprime to $k! (k+1)!$, hence divides $\binom{2k+1}{k}$. Since these primes are pairwise coprime, their product divides $\binom{2k+1}{k}$. Moreover, $2\binom{2k+1}{k} = \binom{2k+1}{k} + \binom{2k+1}{k+1} \le 2^{2k+1}$, so $\binom{2k+1}{k} \le 4^k$. Thus
     $$\Theta(2k+1) = \Theta(k+1) \prod_{k+1 < p \le 2k+1} p \le 4^k \cdot 4^k = 4^{2k}.$$

3. **$p$-adic valuation of $\binom{2m}{m}$ via Legendre's formula:** For any prime $p$ and $K$ with $2m < p^K$,
   $$v_p\!\left(\binom{2m}{m}\right) = \sum_{j=1}^{K} \left(\left\lfloor \frac{2m}{p^j} \right\rfloor - 2\left\lfloor \frac{m}{p^j} \right\rfloor\right).$$
   Each summand lies in $\{0, 1\}$ and vanishes whenever $p^j > 2m$. Therefore:
   - $p^{v_p(\binom{2m}{m})} \le 2m$ for every prime $p$;
   - if $p^2 > 2m$, then $v_p(\binom{2m}{m}) \le 1$;
   - if $m \ge 5$ and $\frac{2}{3} m < p \le m$, then $9p^2 > 4m^2 \ge 20m > 18m \implies p^2 > 2m$, and $\lfloor 2m/p \rfloor = 2$, $\lfloor m/p \rfloor = 1$, so $v_p(\binom{2m}{m}) = 2 - 2\cdot 1 = 0$.

4. **Factorization of $\binom{2m}{m}$ into four prime buckets:** Let $m \ge 5$, $s = \lfloor \sqrt{2m} \rfloor$, $t = \lfloor 2m/3 \rfloor$, and $r = \pi(2m) - \pi(m)$. By the Fundamental Theorem of Arithmetic (since every prime divisor of $\binom{2m}{m}$ divides $(2m)!$ and is hence $\le 2m$),
   $$\binom{2m}{m} = \prod_{p \le s} p^{v_p} \cdot \prod_{s < p \le t} p^{v_p} \cdot \prod_{t < p \le m} p^{v_p} \cdot \prod_{m < p \le 2m} p^{v_p}.$$
   Bounding each bucket in turn:
   - $p \le s$: there are at most $s$ primes in $[1, s]$, each contributing $\le 2m$, so $\prod_{p \le s} p^{v_p} \le (2m)^s$;
   - $s < p \le t$: here $p^2 > 2m$, so $v_p \le 1$ and $\prod_{s < p \le t} p^{v_p} \le \Theta(t) \le 4^{t-1} \le 4^t$;
   - $t < p \le m$: here $v_p = 0$, so the product is $1$;
   - $m < p \le 2m$: there are $r$ primes, each contributing $\le 2m$, so $\prod_{m < p \le 2m} p^{v_p} \le (2m)^r$.

Combining with $4^m \le (2m + 1)\binom{2m}{m}$ and dividing both sides by $4^t > 0$ gives:

**Proposition 1 (Erdős prime count inequality).** *For every integer $m \ge 5$,*

$$4^{m - \lfloor 2m/3 \rfloor} \le (2m + 1) \cdot (2m)^{\lfloor \sqrt{2m} \rfloor + r}.$$

---

### 3.4. Pure-Integer Exponential Bound and Completion of the Proof

**Lemma 4.** *For every integer $s \ge 80$,*

$$(s + 1)^{24s + 12} < 4^{s^2}.$$

*Proof.* We first verify four finite integer inequalities:
$$81^{10} < 2^{64}, \qquad 82^3 < 2^{20}, \qquad 82^{12} < 2 \cdot 81^{12}, \qquad 83^{12} < 2 \cdot 82^{12}.$$

**Auxiliary claim:** $(s + 2)^{24} \le 2^{2s + 1}$ for all $s \ge 80$.
- *Base $s = 80$:* $82^{24} = (82^3)^8 < (2^{20})^8 = 2^{160} < 2^{161}$.
- *Step $s \to s + 1$ ($s \ge 80$):* Since $82(s+3) \le 83(s+2)$ and $83^{24} = (83^{12})^2 < (2 \cdot 82^{12})^2 = 4 \cdot 82^{24}$, cancelling $82^{24}$ gives $(s+3)^{24} \le 4(s+2)^{24} \le 4 \cdot 2^{2s+1} = 2^{2(s+1)+1}$.

Now induct on $s \ge 80$ for $(s + 1)^{24s + 12} < 4^{s^2}$:
- *Base $s = 80$:*
  $$81^{1932} \le 81^{1940} = (81^{10})^{194} < (2^{64})^{194} = 2^{12416} < 2^{12800} = 4^{6400} = 4^{80^2}.$$
- *Step $s \to s + 1$ ($s \ge 80$):* Since $81(s + 2) \le 82(s + 1)$ and $82^{24s+12} = (82^{12})^{2s+1} < (2 \cdot 81^{12})^{2s+1} = 2^{2s+1} \cdot 81^{24s+12}$, cancelling $81^{24s+12}$ gives
  $$(s + 2)^{24s + 12} \le 2^{2s + 1} (s + 1)^{24s + 12}.$$
  Multiplying by $(s + 2)^{24} \le 2^{2s + 1}$ and applying the inductive hypothesis yields
  $$(s + 2)^{24(s + 1) + 12} \le 4^{2s + 1} (s + 1)^{24s + 12} < 4^{2s + 1} \cdot 4^{s^2} = 4^{(s + 1)^2}. \qquad \square$$

**Proof of Theorem 1 for $p \ge 6401$.** Let $p \ge 6401$ be prime. Then $p$ is odd, so $p = 2m + 1$ with $m \ge 3200$. Set $s = \lfloor \sqrt{2m} \rfloor$ and $r = \pi(2m) - \pi(m)$. Since $2m \ge 6400 = 80^2$, we have $s \ge 80$.

Suppose for contradiction that $r \le s$. By Proposition 1,
$$4^{m - \lfloor 2m/3 \rfloor} \le (2m + 1) \cdot (2m)^{s + r} \le (2m + 1) \cdot (2m)^{2s}.$$
Raise both sides to the 6th power:
- On the left, since $3(m - \lfloor 2m/3 \rfloor) \ge m$, we have $6(m - \lfloor 2m/3 \rfloor) \ge 2m \ge s^2$, so $4^{s^2} \le \bigl(4^{m - \lfloor 2m/3 \rfloor}\bigr)^6$.
- On the right, since $2m < (s + 1)^2$, we have $2m + 1 \le (s + 1)^2$ and $2m \le (s + 1)^2$, so
  $$\bigl((2m + 1) \cdot (2m)^{2s}\bigr)^6 \le \bigl((s + 1)^2 \cdot (s + 1)^{4s}\bigr)^6 = (s + 1)^{24s + 12}.$$

Thus $4^{s^2} \le (s + 1)^{24s + 12}$, contradicting Lemma 4!

Hence $r \ge s + 1$. By Lemma 2 and $2m < (s + 1)^2$,
$$R(p) \ge r(r + 1) \ge (s + 1)(s + 2) = (s + 1)^2 + (s + 1) > 2m + 1 = p.$$

Combining this with Section 3.2 establishes $R(p) > p$ for all primes $p \ge 17$. Since $p_7 = 17$ and $p_n$ is strictly increasing, $a(n) = R(p_n) > p_n$ for all $n > 6$. Finally, checking $n = 1, \dots, 6$ directly ($a(1)=0 < 2$, $a(2)=1 < 3$, $a(3)=3 < 5$, $a(4)=4 < 7$, $a(5)=8 < 11$, $a(6) = 13 = p_6$) shows that $n = 6$ is the unique positive integer satisfying $a(n) = p_n$. $\blacksquare$

---

## 4. Machine Verification Summary

- **Standalone Lean 4 (`lean/OEISA033955.lean`):** Establishes the universal proof for all $n$ with **Lean 4.36.0** (`lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/OEISA033955.lean` exits 0 with zero warnings), using **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, and **standard axioms only** (`[propext, Classical.choice, Quot.sound]`):
  - `OEISA033955.oeis_a033955_conjecture : ∀ (n : Nat), 6 < n → nthPrime n < a n`
  - `OEISA033955.oeis_a033955_unique_fixed_point : ∀ (n : Nat), 1 ≤ n → (a n = nthPrime n ↔ n = 6)`
- **Independent Python Finite Checks (`scripts/verify.py`):** Performs finite computational checks complementary to the universal Lean 4 proof: matches all 53 published OEIS prefix terms, verifies $a(n) > p_n$ for $7 \le n \le 10000$ ($p_{10000} = 104729$) with unique fixed point $n = 6$, exhaustively checks the 10 small primes in $[17, 56]$ and all 14 four-prime ladder intervals covering $[57, 6401]$, and spot-checks the four integer induction constants together with finite ranges of the primorial bound ($1 \le n \le 500$), exponential inequality ($80 \le s \le 150$), Erdős prime-count bound ($5 \le m \le 200$), and both $r \ge s + 1$ and $r(r+1) > 2m+1$ ($3200 \le m \le 3500$).
