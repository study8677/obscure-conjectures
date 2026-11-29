# Disproof of the Distance Laplacian & Distance Signless Laplacian Brouwer-Type Conjectures

Standalone pure Lean 4 formalization (conditional on an explicit ordered orthogonal eigendecomposition premise over an abstract `OrdCommRing K`, discharged mathematically for real symmetric matrices by the classical real spectral theorem) + reproducible Python verification proving elementary, $\Omega(n^3)$-margin counterexample families (each of diameter $\ge 3$) that **simultaneously refute**:

1. **Alhevaz–Baghipur–Ganie–Pirzada (2021)** (*Linear Multilinear Algebra* 69(13), 2423–2440, Problem 1): the Distance Signless Laplacian Brouwer-type conjecture asserting $U_r^Q(G) \le W(G) + \binom{r+2}{3}$ for all **non-path** connected graphs $G$ (refuted by our non-path broom and lollipop families in Theorems B2 and B3; the path result in Theorem B1 is an auxiliary theorem).
2. **Mushtaq–Pirzada–Khan (2026) / Silin Huang (2026, `arXiv:2606.06945` v1)** (following **Zhou–Wang–Chai 2025**, who asked which connected graphs satisfy the inequality): the all-connected Distance Laplacian Brouwer-type conjecture $U_r^L(G) \le W(G) + \binom{r+2}{3}$ (Huang separately classifies the diameter-2 case in Theorem 4.8; diameter $\ge 3$ is a property of our new infinite counterexample families rather than a hypothesis of the all-connected conjecture).

See [`DISPROOF.md`](DISPROOF.md) for the complete mathematical writeup, exact literature scoping, and structural findings, and [`codex_review.md`](codex_review.md) for the independent audit log.

---

## Summary of Formally Verified Theorems (`lean/Disproof.lean`)

- **Zero external dependencies** (pure Lean 4 core — compiles directly with `lean -DwarningAsError=true lean/Disproof.lean`, no Mathlib required).
- **Zero `sorry`**, **zero `native_decide`**, **standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`).
- **True graph distances verified from adjacency** (`IsDist` via explicit walks + 1-Lipschitz lower bounds).
- **Formalization boundary (abstract spectral premise):** All spectral disproofs are proved over an arbitrary nontrivial linearly ordered commutative ring `OrdCommRing K` **conditional on a supplied ordered orthogonal eigendecomposition** (`EigenDecomp K n M V lam`). For real symmetric matrices $D^L(G)$ and $D^Q(G)$ over $\mathbb{R}$, this premise is discharged mathematically by the classical real spectral theorem, which is not re-proved inside this standalone Mathlib-free Lean file.

| Result | Graph Family | Structural Proof | Range | Inequality Refuted | Lean Theorem(s) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Theorem A1** | Path $P_n$ | `pathDist_isDist` | All $n \ge 4$ ($r = n-2$) | $D^L$ ($\Omega(n^2)$ excess) | `path_dl_brouwer_disproof` |
| **Theorem A2** | Broom $B_{n-2,2}$ | Non-path tree (`broom_has_deg3`) | All $n \ge 5$ ($r = n-2$) | $D^L$ ($\Omega(n^2)$ excess) | `broom_dl_brouwer_disproof` |
| **Theorem A3** | Lollipop $L_{n-3,3}$ | Contains $K_3$ (`lollipop_has_triangle`) | All $n \ge 5$ ($r = n-2$) | $D^L$ ($\Omega(n^2)$ excess) | `lollipop_dl_brouwer_disproof` |
| **Theorem B1** | Path $P_{3m}$ | `pathDist_isDist` | All $m \ge 3$ ($r = 2m$) | $D^L$ (and auxiliary $D^Q$ theorem; paths are excluded by Alhevaz et al. 2021) | `path_dl_cubic_disproof`, `path_dq_cubic_disproof` *(auxiliary for $D^Q$)* |
| **Theorem B2** | Broom $B_{3m-2,2}$ | Non-path tree (`broom_has_deg3`) | All $m \ge 4$ ($r = 2m$) | **Both $D^L$ & non-path $D^Q$** ($\frac{5}{6}m^3 - O(m^2)$) | `broom_dl_cubic_disproof`, `broom_dq_cubic_disproof` |
| **Theorem B3** | Lollipop $L_{3m-3,3}$ | Contains $K_3$ (`lollipop_has_triangle`) | All $m \ge 4$ ($r = 2m$) | **Both $D^L$ & non-path $D^Q$** ($\frac{5}{6}m^3 - O(m^2)$) | `lollipop_dl_cubic_disproof`, `lollipop_dq_cubic_disproof` |

---

## Reproducing Verification

### 1. Lean 4 Formal Proof (tested on Lean 4.36.0)
```bash
lean -DwarningAsError=true lean/Disproof.lean
```
Expected: exits with code `0`, zero errors, zero warnings, and `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` (or `[propext, Quot.sound]`).

### 2. Python Independent Verification & Rational Ky Fan Certificates
```bash
python3 scripts/verify_disproof.py
```
Requires `numpy` and `networkx`. Independently checks:
- **Exact integer / rational checks:** distance matrices, transmissions, Wiener indices, Theorem A Rayleigh lower bounds, and Theorem B diagonal excesses on sampled finite orders; constant/trace coefficients of the integer characteristic polynomial via Faddeev–LeVerrier; and 7 exact rational Ky Fan variational **lower-bound** certificates (`fractions.Fraction`) for $P_4, P_5, B_{3,2}, L_{2,3}, S_{3,3}, K_3+[2,2,1], \mathrm{UC}(6,1)$.
- **Floating-point numerical checks:** NumPy eigenvalue partial sums for the sampled Theorem A orders (paths, brooms, lollipops) and Theorem B orders (brooms and lollipops; paths receive exact diagonal checks only in Theorem B), plus finite $10^{-9}$-tolerance scans over all connected Graph Atlas graphs of order $3 \le n \le 7$ and all non-isomorphic trees on $n = 4..12$ vertices.
