# Disproof of the OEIS A393794 Uniqueness Conjecture

**Status:** **DISPROVED** (Lean 4 formal disproof for all $n \ge 5$ + C++ exhaustive search up to $10^9 - 1$ + Codex adversarial audit)

## 摘要 / Summary

针对 **OEIS [A393794](https://oeis.org/A393794)**（Remco Havenaar, Feb 27, 2026）提出的开放猜想：

> 设 $T(x) = |x - \operatorname{rev}(x)| + \operatorname{rev}(|x - \operatorname{rev}(x)|)$ 为十进制 1089 变换，令 $a(n) = 110(10^{n+1}-1)$（$n \ge 1$）。猜想：对所有 $n \ge 1$，$a(n)$ 是全部 $(n+4)$ 位数中 $T$ 的**唯一**不动点。

本文彻底**证伪**了该猜想，并给出基于 A001232 提升子族的无穷反例构造：

1. **首个反例（$n = 5$，9 位数）**：$x = 108910890 \neq a(5) = 109999890$，满足 $T(108910890) = 108910890$（恰好落在原作者穷举范围 $n=1..4$ 后的第一个未检验位数）。
2. **全范围无穷反例族（对所有 $n \ge 5$ 均不唯一）**：对**任意** $n \ge 5$，显式整数
   $$b(n) = 10890\bigl(10^{n-1} + 1\bigr)$$
   都是 $(n+4)$ 位整数，满足 $b(n) \neq a(n)$ 且 $T(b(n)) = b(n)$。结合 $[0, 10^9 - 1]$ 穷举结果，唯一性**当且仅当** $n \in \{1, 2, 3, 4\}$ 时成立。
3. **一般提升定理与 Fibonacci 下界**：对任意满足 $\operatorname{rev}(k) = 9k$ 的正整数 $k \in \mathrm{A001232}$，$x = 10k$ 均为 $T$ 的不动点；由此仅该提升子族 $10 \cdot \mathrm{A001232}$ 在 $(n+4)$ 位数中就精确贡献 $F_{\lfloor (n+1)/2 \rfloor}$ 个不动点（$n = 1..14$ 为 $1,1,1,1,2,2,3,3,5,5,8,8,13,13$），给出 $(n+4)$ 位不动点总数的指数级下界。
4. **C++ 穷举验证（最小性）**：遍历全部非负整数 $[0, 10^9 - 1]$，确认 9 位及以下全部不动点恰好为 $\{0, 10890, 109890, 1099890, 10999890, 108910890, 109999890\}$，证实 $n = 5$ 是最小反例位数。
5. **Lean 4 形式化验证**：[`lean/Disproof.lean`](lean/Disproof.lean) 在纯 Lean 4 下通过编译（零 `sorryAx`、零 `native_decide`，`#print axioms` 仅依赖标准公理 `[propext, Classical.choice, Quot.sound]`），形式化证明了提升定理、$a(n)$ 的不动点性质、对所有 $n \ge 5$ 的无穷反例族 $b(n)$、$n=5$ 反例见证及唯一性猜想的否定（$n=5$ 的最小性由 C++ 穷举验证）。

---

## Repository Contents

- [`DISPROOF.md`](DISPROOF.md) — Complete mathematical disproof, theorem statements, and explicit separation of formal vs. computational verification.
- [`lean/Disproof.lean`](lean/Disproof.lean) — Pure Lean 4 formal proof (zero `sorry`, compiles standalone in ~4s).
- [`scripts/exhaustive_search.cpp`](scripts/exhaustive_search.cpp) — C++ exhaustive search of all $x \in [0, 10^9 - 1]$.
- [`scripts/verify.py`](scripts/verify.py) — Independent Python verification of $n = 5..100$, short-length edge cases, and Fibonacci counts of $10 \cdot \mathrm{A001232}$.
- [`codex_review.md`](codex_review.md) — Independent adversarial peer review performed by Codex CLI and revision log.

---

## Reproduction

### 1. Lean 4 Formal Verification
```bash
lean lean/Disproof.lean
```
Expected output: exit code `0` with only standard axioms `[propext, Classical.choice, Quot.sound]` and zero `sorryAx`.

### 2. Python Independent Verification
```bash
python3 scripts/verify.py
```

### 3. C++ Exhaustive Search over $[0, 10^9 - 1]$ (All $\le 9$-digit Non-Negative Integers)
```bash
g++ -O3 scripts/exhaustive_search.cpp -o scripts/exhaustive_search && ./scripts/exhaustive_search
```
