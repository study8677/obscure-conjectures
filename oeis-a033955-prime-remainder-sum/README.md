# Proof of the OEIS A033955 Conjecture (Alonso del Arte, 2026)

A complete, elementary, and **standalone Lean 4–verified** proof of the open conjecture on **[OEIS A033955](https://oeis.org/A033955)** proposed by Alonso del Arte on July 27, 2026.

## Conjecture Statement / 猜想陈述

Let $p_n$ denote the $n$-th prime ($p_1 = 2, p_2 = 3, p_3 = 5, p_4 = 7, p_5 = 11, p_6 = 13, \dots$) and define OEIS **A033955** by

$$a(n) = \sum_{k=1}^{n-1} \bigl(p_n \bmod p_k\bigr) \qquad (n \ge 1).$$

- **Main Theorem (`oeis_a033955_conjecture`):** For all $n > 6$, $a(n) > p_n$.
- **Corollary (`oeis_a033955_unique_fixed_point`):** For all $n \ge 1$, $a(n) = p_n \iff n = 6$ (where $a(6) = p_6 = 13$).

### 中文简介

设 $p_n$ 为第 $n$ 个素数，OEIS **A033955** 定义为 $a(n) = \sum_{k=1}^{n-1} (p_n \bmod p_k)$。Alonso del Arte 于 2026 年 7 月 27 日提出猜想：对所有 $n > 6$ 均有 $a(n) > p_n$，从而 $a(6) = p_6 = 13$ 是序列中唯一满足 $a(n) = p_n$ 的项。

本仓库给出该猜想的**完全初等证明**与**零依赖纯 Lean 4 形式化验证**：
1. **大素数区间 ($p = 2m + 1 \ge 6401$):** 区间 $(m, 2m]$ 中的每个素数 $q$ 都是奇数且满足 $q < p < 2q$，故余数 $p \bmod q = p - q$ 是互不相同的正偶数。若该区间内有 $r$ 个素数，则 $a(n) \ge 2 + 4 + \dots + 2r = r(r+1)$。利用 Erdős 1932 年证明 Bertrand 假设的纯初等方法（中心二项式系数 $\binom{2m}{m}$、素数阶乘上界 $\Theta(n) \le 4^{n-1}$ 与 Legendre 公式），得到纯整数不等式 $4^{m - \lfloor 2m/3 \rfloor} \le (2m + 1)(2m)^{\lfloor \sqrt{2m} \rfloor + r}$；再通过纯自然数归纳证明对所有 $s \ge 80$ 有 $(s+1)^{24s+12} < 4^{s^2}$，从而迫使 $r > \lfloor \sqrt{2m} \rfloor$，立即推得 $a(n) \ge r(r+1) > 2m + 1 = p$。
2. **中段区间 ($57 \le N \le 6401$):** 构造 14 个相邻区间，每个区间仅需 4 个显式素数 $q_1 < q_2 < q_3 < q_4$（满足 $2q_1 > U$、$q_4 < L$ 且 $\sum q_i < 3L$），一步即证区间内所有整数满足 $\sum_{i=1}^4 (N \bmod q_i) = 4N - \sum q_i > N$。
3. **小素数区间 ($17 \le p \le 56$) 与初值 ($1 \le n \le 6$):** 在 Lean 4 内核中直接归约验证（仅用 `decide`，不使用 `native_decide`）。

## Repository Structure

| File | Description |
| :--- | :--- |
| [PROOF.md](PROOF.md) | Complete publication-grade mathematical proof (zero analytic number theory, zero real logs). |
| [lean/OEISA033955.lean](lean/OEISA033955.lean) | Standalone pure Lean 4 universal formal proof (Lean `v4.36.0`, zero warnings under `-DwarningAsError=true`, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only). |
| [scripts/verify.py](scripts/verify.py) | Independent finite Python checks: 53 OEIS prefix terms, $1 \le n \le 10000$ ($p_{10000} = 104729$), 10 small primes in $[17, 56]$, 14 ladder intervals covering $[57, 6401]$, the 4 induction constants, and finite-range spot-checks (primorial $1 \le n \le 500$, exponential $80 \le s \le 150$, Erdős bound $5 \le m \le 200$, and both $r \ge s + 1$ and $r(r+1) > 2m+1$ for $3200 \le m \le 3500$; the universal proof for all $n$ is established in Lean 4). |
| [codex_review.md](codex_review.md) | Adversarial peer review record. |

## Verification

### Lean 4 Formal Proof

Requires only the pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`; no `lake` dependencies or Mathlib needed). Compiles cleanly with zero warnings even when warnings are treated as errors:

```bash
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/OEISA033955.lean
```

Expected output:

```text
'OEISA033955.oeis_a033955_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'OEISA033955.oeis_a033955_unique_fixed_point' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent Finite Python Checks

```bash
python3 scripts/verify.py
```

Checks the 53 published OEIS prefix terms, $1 \le n \le 10000$, all 10 small primes in $[17, 56]$, all 14 four-prime ladder intervals covering $[57, 6401]$, the 4 integer induction constants, and finite-range spot-checks of the primorial ($1 \le n \le 500$), exponential ($80 \le s \le 150$), and Erdős bounds ($5 \le m \le 200$ and $3200 \le m \le 3500$). All universal statements are proved formally in [lean/OEISA033955.lean](lean/OEISA033955.lean).

## Reference

- OEIS Foundation Inc., Entry [A033955](https://oeis.org/A033955), *Sum of the remainders when the n-th prime is divided by primes up to the (n-1)-th prime*, conjecture added by Alonso del Arte (Jul 27, 2026).
- P. Erdős, *Beweis eines Satzes von Tschebyschef*, Acta Litt. Sci. Szeged **5** (1932), 194–198.
