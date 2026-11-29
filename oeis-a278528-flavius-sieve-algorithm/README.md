# Proof and Lean 4 Formalization of Mikhail Kurkov's Conjecture for OEIS A278528

This repository contains a complete, self-contained mathematical proof and a standalone pure **Lean 4** formalization (zero `sorry`, zero `native_decide`, zero external dependencies) of **Mikhail Kurkov's May 19, 2025 conjecture** on [OEIS A278528](https://oeis.org/A278528) (elimination round in the Flavius Josephus sieve, [OEIS A000960](https://oeis.org/A000960)).

## The Conjecture (OEIS A278528)

Let $a(n)$ be the round in which $n \ge 1$ is removed in the Flavius Josephus sieve (starting from $1, 2, 3, \dots$ and deleting every $(r+1)$-st remaining term in round $r = 1, 2, \dots$), or $0$ if $n$ is never removed (when $n$ belongs to OEIS A000960).

> **Conjecture (Mikhail Kurkov, May 19, 2025):**
> $a(n) = [C > 0] \cdot C$, where we start with $A := n$, $B := n - 1$, $C := 0$, $m := 0$, and until $A = B$ consecutively apply:
> $$m := m + 1, \quad C := A - B, \quad A := |A - m - (A \bmod m)|, \quad B := |B - m - (B \bmod m)|.$$

## Main Result (Stronger Signed Classification Theorem)

We prove not only Kurkov's conjecture, but also the exact signed meaning of $C$ for survivors and the exact stopping time:

- **Eliminated integers:** If $n$ is removed in round $r \ge 1$, Kurkov's loop halts at exact step $T = r + 1$ with $C_T = +r$, so $[C_T > 0] \cdot C_T = r = a(n)$.
- **Surviving integers (OEIS A000960):** If $n$ is never removed and is the $k$-th term of A000960 ($k \ge 1$), Kurkov's loop halts at exact step $T = k + 1$ with $C_T = -k$, so $[C_T > 0] \cdot C_T = 0 = a(n)$.
- In all cases, $A_t, B_t \ge 0$ for all $t \ge 0$, and the exact stopping time is $T = |C_T| + 1$.

### Core Proof Idea

Let $x_r$ denote the $1$-based position of $n$ in the Flavius sieve just before round $r$ ($x_1 = n$, and $x_{r+1} = x_r - \lfloor x_r / (r + 1) \rfloor$ while $x_r > r$ and $(r + 1) \nmid x_r$). While $x_m > m$, Kurkov's state after step $m \ge 1$ satisfies the exact algebraic invariant
$$A_m = m(x_m - m), \qquad B_m = m(x_m - m - 1).$$
Because $f_k(z) = |z - k - (z \bmod k)|$ equals $k$ for $z < k$ and $k(\lfloor z/k \rfloor - 1)$ for $z \ge k$, dividing $A_m$ and $B_m$ by $m + 1$ via the identity
$$m(x_m - m) = (x_m - q - m)(m + 1) + (m - r) \qquad \big(x_m = q(m + 1) + r\big)$$
synchronizes Kurkov's step with the Flavius sieve round $m$:
- When $r = 0$ (elimination at round $m$), $A_m$ and $B_m$ share the same quotient by $m + 1$, so $A_{m+1} = B_{m+1}$ immediately with $C_{m+1} = m$.
- When $1 \le r \le m$ and $x_{m+1} = m + 1$ (permanent survival at rank $k = m + 1$), step $m + 1$ produces $(A_{m+1}, B_{m+1}) = (0, m + 1)$, and step $m + 2$ yields $C_{m+2} = -(m + 1)$ and $A_{m+2} = B_{m+2} = m + 2$.
- When $1 \le r \le m$ and $x_{m+1} > m + 1$, the invariant advances cleanly to $m + 1$.

See [PROOF.md](PROOF.md) for the complete mathematical proof.

## Repository Contents

- [PROOF.md](PROOF.md) — Complete self-contained mathematical proof.
- [lean/OEISA278528.lean](lean/OEISA278528.lean) — Standalone pure Lean 4 formalization connecting Kurkov's verbatim algorithm directly to both the position recurrence and the literal list-filtering Flavius sieve.
- [scripts/verify_sieve.cpp](scripts/verify_sieve.cpp) — C++ computational verification checking the first 120 embedded OEIS A278528 terms and cross-checking Kurkov's algorithm against the exact Flavius position recurrence across all $1 \le n \le 10^7$.
- [codex_review.md](codex_review.md) — Independent adversarial peer review log by Codex CLI.

## Verification

### Lean 4 Formal Verification

Requires only a standard Lean 4 installation (tested on Lean `4.36.0`, zero Mathlib or external dependencies):

```bash
lean lean/OEISA278528.lean
```

Expected output:
```text
'OEISA278528.kurkov_conjecture_A278528' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEISA278528.kurkov_vs_literal_flavius_sieve' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEISA278528.kurkovIter_nonneg' depends on axioms: [propext, Quot.sound]
```

### Computational Verification ($1 \le n \le 10^7$)

```bash
g++ -O3 -std=c++17 scripts/verify_sieve.cpp -o /tmp/verify_sieve && /tmp/verify_sieve
```

Verified with **0 mismatches** on all 120 embedded OEIS A278528 terms and across all $1 \le n \le 10{,}000{,}000$ comparing Kurkov's algorithm against the exact Flavius position recurrence (including exact agreement on all $3{,}567$ local survivors in that range and maximum step count $3{,}568 = 3{,}567 + 1$ attained at $n = 9{,}987{,}579$).
