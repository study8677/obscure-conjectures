# Disproof of the OEIS A393794 Uniqueness Conjecture

## 1. Original Conjecture Statement

In **OEIS [A393794](https://oeis.org/A393794)** (*"Fixed points of the 1089-trick map $T(n) = |n - \operatorname{reverse}(n)| + \operatorname{reverse}(|n - \operatorname{reverse}(n)|)$"*, authored by **Remco Havenaar**, Feb 27, 2026), the sequence
$$a(n) = 110\bigl(10^{n+1} - 1\bigr) \qquad (n \ge 1)$$
is defined, where $\operatorname{rev}(x)$ denotes the base-10 digit reversal of $x$ with leading zeros dropped (for example, $\operatorname{rev}(10890) = 9801$).

The OEIS entry explicitly states the following conjecture:

> **Conjecture (Havenaar, Feb 27, 2026, OEIS A393794):**
> *"$a(n)$ is the unique fixed point of the 1089-trick map $T$ among all $(n+4)$-digit numbers (verified exhaustively for $n = 1..4$; conjectured for all $n \ge 1$)."*

---

## 2. Main Results

We **disprove** this uniqueness conjecture at the very first unchecked index $n = 5$ (9-digit numbers) and prove that it fails for **every** $n \ge 5$:

### Theorem 1 (Counterexample Witness at $n = 5$, and Computational Minimality)
Among all 9-digit positive integers ($n = 5$), the integer
$$x = 108910890$$
is a fixed point of $T$ distinct from $a(5) = 109999890$:
- $\operatorname{rev}(108910890) = 98019801$ (leading zero dropped),
- $d = |108910890 - 98019801| = 10891089$,
- $\operatorname{rev}(10891089) = 98019801$,
- $T(108910890) = 10891089 + 98019801 = 108910890$.

**Computational verification of minimality (`scripts/exhaustive_search.cpp`):** An exhaustive C++ search over all non-negative integers $x \in [0, 10^9 - 1]$ confirms that the complete set of fixed points of $T$ with at most 9 digits is:
$$\{0,\; 10890,\; 109890,\; 1099890,\; 10999890,\; 108910890,\; 109999890\}.$$
Combining this exhaustive search for $1 \le n \le 4$ with Theorem 3 for all $n \ge 5$, uniqueness holds **if and only if** $n \in \{1, 2, 3, 4\}$ (the exact four cases checked by the author).

### Theorem 2 (General Lift from OEIS A001232)
Let $k \in \mathbb{N}$ satisfy $\operatorname{rev}(k) = 9k$ (the base-10 9-reverse-multiples, **OEIS [A001232](https://oeis.org/A001232)**). Then $x = 10k$ is a fixed point of $T$.

**Proof.**
Since multiplying by $10$ appends a trailing zero, reversing $10k$ drops that leading zero, so $\operatorname{rev}(10k) = \operatorname{rev}(k) = 9k$. Therefore:
$$d = |10k - \operatorname{rev}(10k)| = |10k - 9k| = k,$$
and consequently
$$T(10k) = d + \operatorname{rev}(d) = k + \operatorname{rev}(k) = k + 9k = 10k. \qquad \square$$

### Theorem 3 (Universal Disproof for Every $n \ge 5$)
For every integer $n \ge 5$, define
$$b(n) = 10890\bigl(10^{n-1} + 1\bigr) = 10 \cdot \bigl(1089 \cdot 10^{n-1} + 1089\bigr).$$
Then:
1. **Digit length:** $10^{n+3} \le b(n) < 10^{n+4}$, so $b(n)$ has exactly $n + 4$ digits.
2. **Distinctness from $a(n)$:** Since $10^{n-1} \ge 10^4$,
   $$b(n) = 10890 \cdot 10^{n-1} + 10890 < 11000 \cdot 10^{n-1} - 110 = 110(10^{n+1} - 1) = a(n).$$
3. **Fixed point:** Writing $m = n - 5 \ge 0$, the decimal representation of $k_n = 1089 \cdot 10^{m+4} + 1089$ consists of `1089`, followed by $m$ zeros, followed by `1089`. Its decimal reversal consists of `9801`, followed by $m$ zeros, followed by `9801`, which equals
   $$\operatorname{rev}(k_n) = 9801 \cdot 10^{m+4} + 9801 = 9\bigl(1089 \cdot 10^{m+4} + 1089\bigr) = 9 k_n.$$
   By Theorem 2, $T(b(n)) = T(10 k_n) = 10 k_n = b(n)$. $\square$

---

## 3. Structural Insight: The Lifted Subfamily $10 \cdot \mathrm{A001232}$

The OEIS A393794 entry itself remarked that each $a(n)/10 = 11(10^{n+1} - 1)$ is a *primitive* term of A001232 (not a concatenation of smaller A001232 terms), but overlooked that **non-primitive** (concatenated / zero-padded) terms of A001232 also yield fixed points of $T$ via $x = 10k$.

Because the smallest positive term of A001232 is the 4-digit number $1089$, no concatenation of two A001232 terms can have fewer than $4 + 4 = 8$ digits:
- For $n \in \{1, 2, 3, 4\}$ (5 to 8 digits), the lifted subfamily $10 \cdot \mathrm{A001232}$ contains only $a(n)$, and the exhaustive C++ search over $[0, 10^9 - 1]$ confirms that no other $(n+4)$-digit fixed points exist at these lengths.
- Starting at $n = 5$ (9 digits), concatenated A001232 terms appear (`10891089` $\to$ `108910890`). By Sloane's exact count for $L$-digit terms of A001232 ($F_{\lfloor L/2 \rfloor - 1}$ for $L \ge 4$, with $F_1 = F_2 = 1$), the lifted subfamily $10 \cdot \mathrm{A001232}$ contributes **exactly** $F_{\lfloor (n+1)/2 \rfloor}$ distinct $(n+4)$-digit fixed points ($1, 1, 1, 1, 2, 2, 3, 3, 5, 5, 8, 8, 13, 13, \dots$ for $n = 1, 2, \dots$), giving an exponential Fibonacci lower bound on the total number of $(n+4)$-digit fixed points of $T$. (Whether every positive fixed point of $T$ lies in $10 \cdot \mathrm{A001232}$ for all $n \ge 6$ is not claimed here.)

---

## 4. Verification Scope (Formal Lean 4 vs. Computational)

| Claim | Verification Method |
|---|---|
| General lift: $\operatorname{rev}(k) = 9k \implies T(10k) = 10k$ | **Formally proved in Lean 4** (`fixed_of_nine_reverse_multiple`) |
| $a(n)$ has $(n+4)$ digits and $T(a(n)) = a(n)$ for all $n \ge 1$ | **Formally proved in Lean 4** (`a_is_fixed`) |
| $b(n) = 10890(10^{n-1}+1)$ is an $(n+4)$-digit fixed point $\neq a(n)$ for all $n \ge 5$ | **Formally proved in Lean 4** (`disproof_for_all_ge_5`) |
| Concrete $n = 5$ witness $108910890$ and negation of uniqueness conjecture | **Formally proved in Lean 4** (`counterexample_n5`, `a393794_uniqueness_conjecture_false`) |
| Minimality of $n = 5$ and uniqueness for $n \in \{1, 2, 3, 4\}$ | **Computationally verified** exhaustively over $[0, 10^9 - 1]$ (`scripts/exhaustive_search.cpp`) |
| Exact Fibonacci count $F_{\lfloor(n+1)/2\rfloor}$ for $10 \cdot \mathrm{A001232}$ ($n = 1..14$) | **Computationally verified** (`scripts/verify.py`) + known A001232 enumeration |

The file [`lean/Disproof.lean`](lean/Disproof.lean) compiles standalone with `lean lean/Disproof.lean` (Lean v4.36.0, exit code `0`), with **zero `sorryAx`**, **zero `native_decide`**, and only the standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`.
