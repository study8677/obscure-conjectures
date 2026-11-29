# Proof of Peter Bala's Sparse $q$-Series Identity (OEIS A132411)

**Status:** **PROVED** (Complete elementary proof + standalone pure Lean 4 formal verification + Python verification up to $q^{400}$)

## 摘要 / Summary

针对 **OEIS [A132411](https://oeis.org/A132411)**（Peter Bala, May 10, 2025）提出的稀疏 $q$-级数开放猜想：

$$\sum_{n=0}^{\infty} q^{2n} \prod_{k=2n+2}^{\infty} \bigl(1 - (-q)^k\bigr) = 1 + q^3 + q^8 + q^{15} + q^{24} + \cdots$$

本文给出完整、初等且无分母的严格数学证明，并在纯 Lean 4 中完成形式化验证：

1. **精确形式幂级数恒等式（定理 1）**：在 $\mathbb{Z}[[q]]$ 中严格成立
   $$F(q) := \sum_{n=0}^{\infty} q^{2n} \prod_{k=2n+2}^{\infty} \bigl(1 - (-q)^k\bigr) = \sum_{m=1}^{\infty} q^{m^2 - 1}.$$
   对所有 $N \in \mathbb{N}$，当且仅当存在 $m \ge 1$ 使 $N = m^2 - 1$ 时 $[q^N]\, F(q) = 1$，其余系数全为 $0$。
2. **OEIS A132411 与 Bala 表述差异澄清**：在序列 A132411 本身中，$a(1) = 1$ 是合法项（对应其定义方程的解 $(X, Y) = (1, 0)$），但在精确展开式 $F(q)$ 中 $[q^1]\, F(q) = 0$（与 Bala 自己写出的右端 $1 + q^3 + q^8 + q^{15} + q^{24} + \cdots$ 一致）。因此小笔误仅在于 Bala 的文字把整个序列 A132411 等同于 $F(q)$ 的指数集，而 $F(q)$ 的实际非零指数集严格等于 $\{m^2 - 1 : m \ge 1\} = \mathrm{A005563} = \mathrm{A132411} \setminus \{1\}$。
3. **与经典理论的联系（Euler–Gauss–Fine）**：令 $t = -q$ 并乘以 $t$，原恒等式等价于
   $$\sum_{n=0}^{\infty} t^{2n+1} \prod_{k=2n+2}^{\infty} (1 - t^k) = \frac{1}{2}\left(1 - \frac{(t; t)_\infty}{(-t; t)_\infty}\right) = \sum_{m=1}^{\infty} (-1)^{m-1} t^{m^2},$$
   这直接连通了 **Euler $q$-指数恒等式**与 **Gauss $\theta$-函数恒等式**；在组合上等价于最小部分为奇数的互异分拆按 $(-1)^{\#\{\text{偶部分}\}}$ 加权计数等于正平方数示性函数，模 $2$ 约化即得 **Nathan Fine（1948）奇偶性定理**。
4. **纯 Lean 4 形式化证明**：[`lean/Proof.lean`](lean/Proof.lean) 不依赖 Mathlib、零 `sorry`、零 `native_decide`，通过无分母有限多项式同余（有限 Euler 伸缩恒等式、齐次 $q$-二项式定理、有限 Jacobi/Gauss 同余及模 $t^{2M+1}$ 单位消去）对所有 $N \in \mathbb{N}$ 及任意合法截断 $L, U$（$N \le 2L, N \le U$）完成端到端形式化证明。

---

## Repository Contents

- [`PROOF.md`](PROOF.md) — Complete mathematical proof (both the 5-line conceptual $q$-series derivation and the self-contained denominator-free polynomial proof), clarification of Bala's A132411 prose wording, and connection to Fine's 1948 parity theorem.
- [`lean/Proof.lean`](lean/Proof.lean) — Standalone pure Lean 4 formal proof (`Lean 4.36.0`, zero Mathlib, zero `sorry`, standard kernel axioms only).
- [`scripts/verify.py`](scripts/verify.py) — Independent Python verification of $F(q)$ up to $q^{400}$, selected finite-polynomial specializations ($M = 1..12$; general homogeneous identities and arbitrary-cutoff stabilization are formally proved in Lean), and the signed distinct-part partition identity by DP up to $N = 60$ and direct enumeration up to $N = 35$.
- [`codex_review.md`](codex_review.md) — Independent adversarial peer review performed by Codex CLI.

---

## Reproduction

### 1. Lean 4 Formal Verification
```bash
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Proof.lean
```
(Or `lean lean/Proof.lean` when Lean 4.36.0 is already the active default toolchain.)

Expected output: exit code `0`, zero warnings, zero `sorryAx`, standard axioms only (`[propext, Classical.choice, Quot.sound]`).

### 2. Python Independent Verification
```bash
python3 scripts/verify.py
```
Expected output: exact match of $F(q)$ up to $q^{400}$, selected finite-polynomial specializations for $M = 1..12$, DP partition counts up to $N = 60$, and direct enumeration up to $N = 35$.
