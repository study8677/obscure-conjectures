# OEIS A400778 — Complete Resolution and Standalone Pure Lean 4 Formalization

This repository contains a complete mathematical proof and a **standalone pure Lean 4** formalization (zero external dependencies, no Mathlib, Lean `v4.36.0`) resolving **all six conjecture groups** of [**OEIS A400778**](https://oeis.org/A400778) (authored by Karan Sharma on November 9, 2026; OEIS revision #35 dated November 23, 2026) — the array $T(m, n)$ counting mirror placements on an $m \times n$ dot grid that yield a single closed mirror curve (kolam loop).

**Result:** All six conjectures are **TRUE**.

## Main Theorems

Every theorem below is formally verified in pure Lean 4 with **zero `sorry`**, **zero `native_decide`**, **zero warnings** under `warningAsError = true`, and **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

| Result | Statement | Lean Theorem | File |
| :--- | :--- | :--- | :--- |
| **Master Theorem** | $T(m, n) = 4^{\lfloor ((m-1)(n-1)+1)/2 \rfloor} \det L_O(m, n)$ ($m, n \ge 1$) | `A400778.T_master` | `A400778/PlanarDuality.lean` |
| **Symmetry** | $T(m, n) = T(n, m)$ ($m, n \ge 1$) | `A400778.T_symm` | `A400778/PlanarDuality.lean` |
| **Row 1** *(OEIS formula)* | $T(1, k) = 1$ ($k \ge 1$) | `A400778.T_one_left` | `A400778/Conjectures.lean` |
| **Conjecture 1** | $T(2, k) = 4^{k-1}$ ($k \ge 1$) | `A400778.T_two_eq` | `A400778/Conjectures.lean` |
| **Conjecture 2** | $T(3, k) = 4^{k-1} \cdot \mathrm{A001353}(k)$ ($k \ge 1$) | `A400778.T_three_eq` | `A400778/Conjectures.lean` |
| **Conjecture 3** *(strengthened)* | $T(4, k) = 64\,T(4, k-1) - 512\,T(4, k-2)$ ($k \ge 3$; OEIS states $k \ge 4$) | `A400778.T_four_rec` | `A400778/Conjectures.lean` |
| **Row 4 Closed Form** *(bonus)* | $T(4, k) = 16^{k-1} g_k(2)$ ($k \ge 1$) | `A400778.T_four_closed` | `A400778/Conjectures.lean` |
| **Conjecture 4** *(strengthened)* | $T(5, k) = 256\,T(5, k-1) - 11776\,T(5, k-2) + 65536\,T(5, k-3) - 65536\,T(5, k-4)$ ($k \ge 5$; OEIS states $k \ge 6$) | `A400778.T_five_rec` | `A400778/Conjectures.lean` |
| **Conjecture 5** *(strengthened)* | $T(6, k) = 1024\,T(6, k-1) - 237568\,T(6, k-2) + 12582912\,T(6, k-3) - 150994944\,T(6, k-4)$ ($k \ge 5$; OEIS states $k \ge 6$) | `A400778.T_six_rec` | `A400778/Conjectures.lean` |
| **Row 6 Closed Form** *(bonus)* | $T(6, k) = 64^{k-1} g_k(3) g_k(1)$ ($k \ge 1$) | `A400778.T_six_closed` | `A400778/Conjectures.lean` |
| **Conjecture 6a** | $T(m, n) \le 4^{(m-1)(n-1)}$ ($m, n \ge 1$) | `A400778.T_upper_bound` | `A400778/Conjectures.lean` |
| **Conjecture 6b** | $T(m, n) = 4^{(m-1)(n-1)} \iff m \le 2 \lor n \le 2$ ($m, n \ge 1$) | `A400778.T_upper_bound_eq_iff` | `A400778/Conjectures.lean` |

*Notes on OEIS fidelity:* `T_one_left` proves the row-1 identity stated separately by OEIS. `T_four_rec`, `T_five_rec`, and `T_six_rec` match the OEIS recurrence coefficients verbatim and strengthen the lower bounds from $k \ge 4, 6, 6$ to $k \ge 3, 5, 5$. `T_four_closed`, `det_oddInt_five_R5`, and `T_six_closed` provide explicit closed forms in terms of $g_k(p)$.

## Proof Architecture & Peer Review

See [PROOF.md](PROOF.md) for the complete self-contained mathematical proof and [codex_review.md](codex_review.md) for the independent adversarial peer review report. The formalization mirrors the 5-stage proof chain directly from first principles:

- `A400778/CommRing.lean` — Minimal commutative ring framework (`Int`, `R5 = ℤ[α]/(α²-3α+1)`), finite sums/products, ring homomorphisms.
- `A400778/FinCount.lean` — Finite list counting, bijections, involutions.
- `A400778/MatrixDet.lean` — Determinant via Laplace expansion, Leibniz formula, multiplicativity, transpose, block-triangular & triangular determinants, scaled Sylvester identity, alternating tridiagonal determinant theorem `det_tridiag`.
- `A400778/MatrixTree.lean` — Directed Matrix-Tree Theorem (arborescence sum, upper bound, strict inequality under cycles).
- `A400778/BestTheorem.lean` — $(1, 2)$-balanced simple loopless digraph BEST theorem.
- `A400778/MirrorCurve.lean` — Direct geometric definition of $T(m, n)$ and **Link 1**: $T(m, n) = \det L_{\mathrm{out}}(G_{\mathrm{wall}}(m, n))$.
- `A400778/KnuthSchur.lean` — **Link 2** (rooted scaled-Sylvester line-digraph reduction) and **Link 3** (bipartite Schur complement onto even corners).
- `A400778/PlanarDuality.lean` — **Link 4** (separation-of-variables incidence factorization with unimodular complementary pivot minors), Master Theorem `T_master`, and symmetry `T_symm`.
- `A400778/Conjectures.lean` — All six conjectures via matrix-tree bounds, universal Hadamard-product order-4 recurrence `tridiagSeq_hadamard_rec`, and exact block-diagonalization $P_m L_O(m, k) = D_m P_m$ ($m = 4, 5, 6$).
- `A400778.lean` — Umbrella module re-exporting the full library.
- `scripts/verify.py` — Independent exact-integer Python verification (brute-force enumeration on 14 small grids, exact Links 1–4 cross-checks, all 47 official OEIS A400778 inline data terms through $T(2, 9)$, and all 6 conjectures up to $k = 18$).

## Building and Verifying

### Lean 4 Build (`warningAsError = true`)
```bash
lake build
```

### Axiom Audit
```bash
lake env lean --stdin <<'EOF'
import A400778
#print axioms A400778.T_master
#print axioms A400778.T_symm
#print axioms A400778.T_one_left
#print axioms A400778.T_two_eq
#print axioms A400778.T_three_eq
#print axioms A400778.T_four_closed
#print axioms A400778.T_four_rec
#print axioms A400778.T_five_rec
#print axioms A400778.T_six_closed
#print axioms A400778.T_six_rec
#print axioms A400778.T_upper_bound
#print axioms A400778.T_upper_bound_eq_iff
EOF
```

### Independent Python Verification
```bash
python3 scripts/verify.py
```
