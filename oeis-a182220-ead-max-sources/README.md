# OEIS A182220 — Maximum Sources in Extensional Acyclic Digraphs

A complete, self-contained mathematical proof and standalone **Lean 4** formal verification of **OEIS A182220** (and the exact row support of **OEIS A182162**), resolving all six conjectured formulas recorded on OEIS A182220 (Antti Karttunen 2013, Wesley Ivan Hurt 2014, Paul Barry 2017, Yuchun Ji 2021, Omar E. Pol 2021, and Alexander Krivilev Aug 2026).

## Main Result

An **extensional acyclic digraph (EAD)** on $n$ labeled vertices is a simple directed acyclic graph (no self-loops, no multiple edges) in which distinct vertices have distinct out-neighborhoods ($u \neq v \implies N^+(u) \neq N^+(v)$). A **source** is a vertex of in-degree $0$.

> **Theorem (Complete Characterization of Realizable Source Counts).**
> For every integer $n \ge 1$ and $k \in \mathbb{N}$, there exists an extensional acyclic digraph on $n$ labeled vertices with exactly $k$ sources **if and only if**
> $$1 \le k \le a(n),$$
> where
> $$a(n) = \begin{cases} 1, & n = 1, \\ n - 1 - \lfloor \log_2(n - 1) \rfloor = n - \lceil \log_2 n \rceil, & n \ge 2. \end{cases}$$

In particular:
- The maximum number of sources in an $n$-vertex EAD (**OEIS A182220**) is $a(n)$.
- The row support of **OEIS A182162** (counts of $n$-vertex labeled EADs with $k$ sources) is the contiguous interval $\{1, 2, \dots, a(n)\}$, so the row length of A182162 is also $a(n)$.
- All six conjectured formulas on OEIS A182220 hold on their stated domains (Karttunen's logarithmic form holds already at $n = 2$, while its $\mathrm{A083058}(n-1)+1$ restatement holds for $n \ge 3$; Yuchun Ji's binary-tree height counting conjecture is proved in full, not merely its arithmetic identity).

## Proof Overview

1. **Lower bound $k \ge 1$ (acyclicity):** Every finite nonempty DAG has at least one source; otherwise iterating a predecessor map produces a cycle by the pigeonhole principle.
2. **Upper bound $k \le a(n)$ (extensionality):** Let $S$ be the set of $k$ sources and $R = V \setminus S$ the $n - k$ non-sources. Every edge ends in $R$, so $N^+(u) \subseteq R$ for all $u \in V$. By extensionality, $u \mapsto N^+(u)$ injects $V$ into $\mathcal{P}(R)$, forcing $n \le 2^{n - k}$ and hence $k \le n - \lceil \log_2 n \rceil = a(n)$.
3. **Explicit construction for every $1 \le k \le a(n)$:** For $n \ge 2$, let $r = n - k$ (so $1 \le r < n \le 2^r$). Partition vertices into non-sources $R = \{0, \dots, r-1\}$ and sources $S = \{r, \dots, n-1\}$. Assign bitmasks in $\{0, \dots, 2^r - 1\}$ encoding subsets of $R$:
   - Each non-source $i \in \{0, \dots, r-1\}$ receives bitmask $2^i - 1$, i.e., $N^+(i) = \{0, \dots, i-1\}$.
   - The first source $r$ receives the full bitmask $2^r - 1$, i.e., $N^+(r) = \{0, \dots, r-1\}$, guaranteeing every non-source has in-degree $\ge 1$.
   - The remaining $k - 1$ sources receive distinct unused bitmasks from $\{0, \dots, 2^r - 1\} \setminus \{2^0 - 1, \dots, 2^{r-1} - 1, 2^r - 1\}$.
   Every directed edge $(u, v)$ satisfies $v < u$ (immediate acyclicity), all $n$ bitmasks are distinct (extensionality), and the source set is precisely $\{r, \dots, n-1\}$ of size $k$.

See [PROOF.md](PROOF.md) for the complete mathematical proof and all six OEIS formula derivations.

## Repository Structure

```text
.
├── README.md                  # Overview and verification instructions
├── PROOF.md                   # Complete human-readable proof and OEIS formula derivations
├── codex_review.md            # Independent adversarial peer-review log (Codex CLI)
├── lean/
│   ├── lean-toolchain         # Lean 4 toolchain pin (v4.36.0)
│   ├── lakefile.toml          # Standalone Lake configuration (zero external dependencies)
│   └── OEISA182220.lean       # Complete Lean 4 formalization (zero sorry, standard axioms only)
└── scripts/
    └── verify_small.py        # Exhaustive small-n enumeration and construction sanity checks
```

## Formal Verification (Lean 4)

The Lean 4 proof in [lean/OEISA182220.lean](lean/OEISA182220.lean) is completely standalone (pure Lean 4 core, zero external dependencies, zero `sorry`, zero custom axioms) and compiles in ~3 seconds:

```bash
cd lean
lake build
# or standalone:
lean OEISA182220.lean
```

### Formally Verified Theorems in `OEISA182220.lean`

| Lean Theorem | Statement |
|---|---|
| `OEISA182220.realizable_sourceCount_iff` | `(∃ G : Digraph n, IsEAD G ∧ sourceCount G = k) ↔ (1 ≤ k ∧ k ≤ a182220Formula n)` for all `n ≥ 1` |
| `OEISA182220.a182220_max_sources` | Existence of an EAD with `a(n)` sources AND upper bound `sourceCount G ≤ a(n)` for all EADs on `Fin n` (`n ≥ 1`) |
| `OEISA182220.a182220_at_one` | `a(1) = 1` |
| `OEISA182220.a182220_karttunen` | `a(n) = n - 1 - Nat.log2 (n - 1)` for all `n ≥ 2` (Karttunen 2013; logarithmic form) |
| `OEISA182220.a182220_hurt` | `a(n) = n - 1 - ∑_{i=1..n} sign(⌊(n - 1) / 2^i⌋)` for all `n ≥ 2` (Hurt 2014) |
| `OEISA182220.a182220_barry` | `a(n) = n - ∑_{k=0..n-2} A036987(k)` for all `n ≥ 1` (Barry 2017) |
| `OEISA182220.a182220_ji` | `a(n + 1) = (n - 1) - Nat.log2 n + 1` for all `n ≥ 1` (Ji 2021; arithmetic form) |
| `OEISA182220.isRealizableBinTreeHeight_iff` | `(∃ t : BinTree, t.size = n ∧ t.height = h) ↔ (Nat.log2 n ≤ h ∧ h ≤ n - 1)` for all `n ≥ 1` |
| `OEISA182220.a182220_ji_binTree_heights` | `a(n + 1) = distinctBinTreeHeightsCount n` for all `n ≥ 1` (Ji 2021; full binary-tree counting theorem) |
| `OEISA182220.a182220_pol` | `a(n) = ∑_{k=0..n-1} A347523(k)` for all `n ≥ 1` (Pol 2021) |
| `OEISA182220.a182220_krivilev` | `a(n) = A001855(n - 1) - A061168(n - 1) + 1` for all `n ≥ 2` (Krivilev Aug 2026) |

`#print axioms` confirms every theorem depends solely on standard Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorryAx`, no custom axioms.

## Computational Verification (Python)

```bash
python3 scripts/verify_small.py
```

This script independently verifies:
1. Brute-force enumeration over all $2^{n(n-1)}$ simple labeled digraphs for $n = 1, 2, 3, 4$, reproducing OEIS A182162 rows `{1: 1}`, `{1: 2}`, `{1: 12}`, `{1: 192, 2: 24}` exactly.
2. Exact OEIS A182162 inclusion-exclusion counts for $n = 1, \dots, 30$, confirming row support $\{1, \dots, a(n)\}$.
3. Direct validation of our explicit EAD construction for all 643 realizable $(n, k)$ pairs ($1 \le n \le 40$, $1 \le k \le a(n)$) and all maximum-source graphs for $1 \le n \le 200$.
4. Agreement of all six OEIS A182220 conjectured formulas for $1 \le n \le 200$.
5. Exact binary-tree height sets over all $n$-node rooted binary trees for $1 \le n \le 20$ and explicit tree constructions for all realizable $(n, h)$ pairs with $1 \le n \le 60$ (Yuchun Ji's theorem).
