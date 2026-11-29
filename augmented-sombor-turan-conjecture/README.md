# Complete Proof & Lean 4 Formalization of the Augmented Sombor Index Turán Conjecture (`arXiv:2606.26509`)

This repository contains a **complete, zero-calculus mathematical proof** and a **zero-`sorry`, zero-`native_decide`, zero-dependency Lean 4 formalization** of **Conjecture 4.1** from Chunlei Xu, Kinkar Chandra Das, and Jayanta Bera, *"Structural Properties and Applications of the Augmented Sombor Index"* ([arXiv:2606.26509](https://arxiv.org/abs/2606.26509), July 2026).

## Main Results

1. **Resolution of Xu–Das–Bera Conjecture 4.1 (`ASOTuran.xu_das_bera_conjecture_4_1`, `ASOTuran.xu_das_bera_conjecture_4_1_explicit`):**
   For every $n \ge 3$, $k \ge 2$, every $k$-partite simple graph $G$ of order $n$ containing no isolated edge (i.e., $d_G(u) + d_G(v) \ge 3$ for every edge $uv \in E(G)$), and every Turán graph $T_n(k)$ of order $n$ with $k$ parts,
   $$\operatorname{ASO}(G) \le \operatorname{ASO}\bigl(T_n(k)\bigr),$$
   with **equality if and only if $G \cong T_n(k)$**.

2. **Exact Closed-Form Formula & Typographical Errata (`ASOTuran.turan_aso_formula`):**
   Writing $q = \lfloor n/k \rfloor$ and $r = n \bmod k$, the exact Turán maximum is
   $$\operatorname{ASO}\bigl(T_n(k)\bigr) = r(k - r)(q + 1)q\sqrt{\frac{(n - q - 1)^2 + (n - q)^2}{2n - 2q - 3}} + \binom{r}{2}(q + 1)^2 \frac{n - q - 1}{\sqrt{n - q - 2}} + \binom{k - r}{2}q^2 \frac{n - q}{\sqrt{n - q - 1}},$$
   with the standard zero-edge-count omission convention that any term whose integer prefactor vanishes (e.g., $r = 0$, $r \le 1$, $k - r \le 1$, or $q = 0$) is omitted as $0$ (so no inactive $0/0$ denominator arises, e.g., at $n = 3, k = 2$; in `lean/Proof.lean`, totalized field division and $0 \cdot x = 0$ make inactive terms vanish automatically). This corrects two typographical errors in the displayed formula of Conjecture 4.1 in `arXiv:2606.26509` (which printed $n - 2$ instead of $2n - 2q - 3$ in the first denominator, and omitted the square root on $n - q - 1$ in the third denominator).

3. **First-Principles Edge-Addition Monotonicity (`ASOTuran.aso_add_edge_strict`):**
   Proved from scratch without external dependencies: adding any edge $uv$ with $d_G(u) + d_G(v) \ge 1$ to a graph without isolated edges strictly increases $\operatorname{ASO}(G)$, via the single-edge loss bound $h(d, w) - h(d+1, w) \le \frac{1}{2\sqrt{d}}$ and the new-edge bound $\frac{1}{2}(\sqrt{d_u+1} + \sqrt{d_v+1}) < h(d_u+1, d_v+1)$.

## Proof Idea (Zero-Calculus Balancing & Exact SOS Certificates)

1. **Edge Completion:** By strict edge-addition monotonicity (which applies whenever at least one endpoint has positive degree), any non-empty $k$-partite graph $G$ without isolated edges satisfies $\operatorname{ASO}(G) \le \operatorname{ASO}(K_{s_1, \dots, s_k})$ with equality iff $G = K_{s_1, \dots, s_k}$ (while the edgeless graph $E_n$ satisfies $\operatorname{ASO}(E_n) = 0 < \operatorname{ASO}(T_n(k))$ directly).
2. **Part-Size Balancing $(a, b) \to (a - 1, b + 1)$ ($a \ge b + 2$):**
   - If $b = 0$ and $a < n$, moving a vertex into the empty part strictly adds edges incident to a vertex of positive degree $n - a \ge 1$, so Step 1 applies immediately; if $b = 0$ and $a = n$, the graph is edgeless (adding one edge would create an isolated edge) and a direct comparison yields $\operatorname{ASO}(E_n) = 0 < \operatorname{ASO}(K_{n-1, 1})$.
   - If $b \ge 1$, the net change decomposes as $\Delta \operatorname{ASO} = \Delta_A - \Delta_B$ across the same sharp threshold $\frac{(a - b - 1)\sqrt{n}}{2\sqrt{2}}$:
     - The primary pair gain strictly exceeds the threshold: $\Delta_A > \frac{(a - b - 1)\sqrt{n}}{2\sqrt{2}}$ (`deltaA_gt`).
     - Each nonempty external part $c_i \ge 1$ telescopes into $a - b - 1$ discrete second differences $\Delta^2 g_n(c_i, x)$ bounded by $(n - x - 2)\,\Delta^2 g_n(c_i, x) \le \frac{\sqrt{n}}{2\sqrt{2}}$ (`d2g_bound`), proved purely algebraically via $\sqrt{2nB} \ge \frac{6n + 5B}{8}$ and two affine-in-$n$ degree-4 integer polynomials certified nonnegative on all three domain boundaries by explicit sums of squares (`polyD1_nonneg`, `polyD2_nonneg`). Summing over nonempty external parts gives $\Delta_B \le \frac{(a - b - 1)\sqrt{n}}{2\sqrt{2}} < \Delta_A$.
3. **Potential Termination:** Each balancing step strictly decreases $\Phi(s) = \sum_{i=1}^k s_i^2$ by $2(a - b - 1) \ge 2$, terminating uniquely at the balanced Turán graph $T_n(k)$.

## Files

- [PROOF.md](PROOF.md) — Complete human-readable mathematical proof (all lemmas, explicit SOS decompositions, and errata on the paper's displayed formula).
- [lean/Proof.lean](lean/Proof.lean) — Self-contained Lean 4 (`v4.36.0`) formal proof (zero external dependencies, zero `sorry`, zero `native_decide`, standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` only).
- [scripts/verify.py](scripts/verify.py) — Independent Python verification (exact formula on $893$ $(n, k)$ pairs, exhaustive check over all $32{,}902$ valid labeled graphs on $n \le 6$, exhaustive check over $103{,}520$ complete $k$-partite graphs and $622{,}184$ balancing steps for $n \le 24$, symbolic check of all $6$ SOS certificates, lemma grids, and $2{,}000$ random stress tests).
- [codex_review.md](codex_review.md) — Independent adversarial peer review audit.

## How to Verify

Run all commands sequentially from the repository root:

```bash
# 1. Verify the Lean 4 proof (pure Lean 4 core, no Mathlib needed)
(cd lean && lean -DwarningAsError=true Proof.lean && lake build)

# 2. Check theorem axioms
(cd lean && lake env lean --stdin <<'EOF'
import Proof
#print axioms ASOTuran.xu_das_bera_conjecture_4_1
#print axioms ASOTuran.xu_das_bera_conjecture_4_1_explicit
#print axioms ASOTuran.turan_aso_formula
EOF
)

# 3. Run the independent Python verification script
python3 scripts/verify.py
```
