# On the Two Open Conjectures in Shu Liu, "On Self-orthogonal MDS Codes" (`arXiv:2611.30048v1`)

This repository completely classifies **Conjecture 1** (disproved for all even $q \ge 16$; proved for $q \in \{4, 8\}$) and resolves **Conjecture 2** for all extended GRS codes (every odd prime power $q \ge 3$) — hence unconditionally for all odd primes $q = p$ and for $q = 9$ (leaving hypothetical non-GRS codes over odd nonprime prime powers $q \ge 25$ open) — for the two nonexistence conjectures posed in **Shu Liu**, *"On Self-orthogonal MDS Codes"* (`arXiv:2611.30048v1`, Nov 23, 2026), using the paper's Euclidean inner product ($G G^T = 0$).

## Main Results

| Conjecture | Statement (`arXiv:2611.30048v1`) | Resolution |
| :--- | :--- | :--- |
| **Conjecture 1** | For even $q \ge 4$, no $q$-ary $[q+2, 3]$ Euclidean self-orthogonal MDS code exists. | **COMPLETELY CLASSIFIED (DISPROVED for all $q \ge 16$; TRUE for $q \in \{4, 8\}$).** A $q$-ary $[q+2, 3]$ Euclidean self-orthogonal MDS code exists **if and only if** $q = 2^m \ge 16$. |
| **Conjecture 2** | For odd $q$, no $q$-ary $[q+1, (q-1)/2]$ Euclidean self-orthogonal MDS code exists. | **PROVED FOR ALL EXTENDED GRS CODES (every odd $q \ge 3$) & UNCONDITIONALLY PROVED for all odd primes $q = p$ and $q = 9$.** Open only for hypothetical non-GRS $[q+1, (q-1)/2]_q$ MDS codes over odd nonprime prime powers $q = p^h \ge 25$ (none are known in finite geometry). |

### Key Constructions & Proofs
- **Conjecture 1 (`PROOF.md`, Part I):**
  - **$q = 4, 8$ (nonexistence):** Any $[q+2, 3]_q$ MDS generator matrix normalizes via $\mathrm{GL}_3(\mathbb{F}_q)$ and column permutation (preserving $G G^T = 0$ and retaining nonzero column multipliers) to a scaled normalized bijection $f : \mathbb{F}_q \to \mathbb{F}_q$ with $f(0) = 0, f(1) = 1$. Exhaustive check over all $2! = 2$ and $6! = 720$ bijections yields $1$ and $10$ hyperovals respectively, each admitting a separating quadratic $Q$ vanishing on $q+1$ points and nonzero on the remaining point; Lemma 1.1 then forces $0 = \sum_j Q(u_j \mathbf{p}_j) = u_{j_0}^2 Q(\mathbf{p}_{j_0}) \neq 0$, contradiction.
  - **$q = 16$ (minimal counterexample):** Explicit $[18, 3]_{16}$ code from the irregular Lunelli–Sce / Subiaco hyperoval (`u = [4, 2, 9, 6, 13, 1, 1, 10, 15, 1, ..., 1]`, all $816$ maximal minors nonzero, $G G^T = 0$).
  - **$q = 64$ (exception to this translation-family construction for $m \ge 5$):** Explicit $[66, 3]_{64}$ code from the Subiaco hyperoval (`u = [40, 26, 46, 38, 59, 1, ..., 1]` with $61$ ones, all $45{,}760$ maximal minors nonzero, $G G^T = 0$).
  - **All $q = 2^m$ with $m \ge 5, m \neq 6$ (closed-form infinite family):** Translation hyperoval $\{(1, t, t^r) : t \in \mathbb{F}_q\} \cup \{(0,1,0), (0,0,1)\}$ with $r = 2^k$ ($2 \le k \le m - 2$, $\gcd(k, m) = 1$) and closed-form weights $w(0) = \beta$, $w(t) = t^{-2r} + t^{-2} + \beta$ ($t \neq 0$) for any $\beta \in \mathbb{F}_q$ with $\operatorname{Tr}_{\mathbb{F}_q/\mathbb{F}_2}(\beta) = 1$ (which always exists since $\operatorname{Tr}(x) = \sum_{i=0}^{m-1} x^{2^i}$ has degree $2^{m-1} < 2^m$ and takes values in $\mathbb{F}_2$), $u(t) = \sqrt{w(t)}$, $u_\infty = u_N = 1$.
- **Conjecture 2 (`PROOF.md`, Part II):**
  - **Self-contained proof for all extended GRS codes (every odd $q \ge 3$):** Using the finite-field telescoping Kronecker delta identity $1 - \sum_{j=0}^{q-1} x^{q-1-j} \alpha^j = \delta_{x, \alpha}$, the Gram condition $G G^T = 0$ yields the moment equations $S_s = 0$ ($0 \le s < q - 3$, vacuous at $q = 3$) and $S_{q-3} + v_\infty^2 = 0$, forcing $v_x^2 = v_\infty^2 x^2 + c_1 x + c_0$ on $\mathbb{F}_q$. Completing the square yields $d \in \mathbb{F}_q$ with $\{y^2 + d : y \in \mathbb{F}_q\} \subseteq (\mathbb{F}_q^*)^2$, contradicting $|S_{\mathrm{nz}} \cup \{0\}| = |S_{\mathrm{nz}}| + 1 > |S_{\mathrm{nz}}|$.
  - Combined with a direct check at $q = 3$, **Ball (2012, *J. Eur. Math. Soc.* 14(3), Theorem 1.8 / Corollary 10.2)** for odd primes $q = p \ge 5$, and **Segre (1955, *Ann. Mat. Pura Appl.* (4) 39, pp. 357–379)** classifying $10$-arcs in $\mathrm{PG}(3, 9)$ for $q = 9$ (in each case retaining the original nonzero column multipliers), this proves Conjecture 2 unconditionally for **every odd prime $q = p$** and for **$q = 9$**.

## Directory Structure & Verification Scope

- [`PROOF.md`](PROOF.md) — Complete mathematical proofs, explicit counterexamples, citations, and exact Lean formalization scope.
- [`codex_review.md`](codex_review.md) — Adversarial peer-review report.
- [`scripts/verify.py`](scripts/verify.py) — Independent Python verification with exact per-regime coverage:
  - $q = 4, 8$: enumerates all $2!$ and $6!$ normalized bijections, finding $1$ and $10$ hyperovals respectively with a separating quadratic for each (at $q = 8$, slope filtering precedes the determinant check on survivors).
  - $q = 16, 32, 64$: verifies nonzero multipliers, $G G^T = 0$, and **all** $816$, $5{,}984$, and $45{,}760$ maximal $3 \times 3$ minors respectively.
  - $q = 128, 256, 512, 1024$: verifies nonzero multipliers and $G G^T = 0$ for a selected trace-one parameter in each case (does not enumerate minors).
  - Odd $q = 3, 5, 7, 9, 11, 13$: checks the Kronecker delta identity on all field-element pairs and rules out quadratics with nonzero square leading coefficient taking only nonzero square values (does not enumerate MDS codes or verify external classifications).
- [`lean/Conj1_Complete.lean`](lean/Conj1_Complete.lean) — Standalone pure Lean 4 (`v4.36.0`) **partial formalization** of the key algebraic components and concrete disproofs for Conjecture 1:
  - Unconditionally proves `conj1_disproof_q16` (all $816$ minors + $G G^T = 0$), `conj1_disproof_q64` (slope-surjectivity MDS proof + $G G^T = 0$), `regular_hyperoval_not_self_orthogonal`, and `exists_coprime_exp`.
  - Proves `thCol_mds` and `thCol_self_orthogonal` conditionally on any `TranslationHyperovalField` instance, and checks the finite separating-quadratic Boolean certificates `q4_all_normalized_hyperovals_regular` and `q8_all_normalized_hyperovals_regular` (frame normalization, permutation exhaustiveness, $q = 8$ slope-to-determinant link, and finite-field instance construction for all $m \ge 5, m \neq 6$ are proved in `PROOF.md`).
- [`lean/Conj2_ExtendedGRS.lean`](lean/Conj2_ExtendedGRS.lean) — Standalone pure Lean 4 (`v4.36.0`) formalization of Theorem 2.1:
  - Unconditionally proves `kronecker_delta_identity`, the matrix-to-moment bridge `extendedGRSMatrixSO_to_moments` (with the corrected `s < q - 3` low-moment range, vacuous at $q = 3$), and `no_self_orthogonal_extended_grs_matrix` for any `OddFiniteField` of odd order $q \ge 3$, instantiated concretely on $\mathbb{F}_3$ (with regression tests `q3_orth_low_vacuous`, `q3_matrix_single_gram_eq`), $\mathbb{F}_7$, and $\mathbb{F}_9$. (The external arc classifications of Ball 2012 and Segre 1955 are cited in `PROOF.md`.)

## Verification Commands

```bash
# Independent Python verification
python3 scripts/verify.py

# Pure Lean 4 formal verification (zero Mathlib, zero sorry, zero native_decide)
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Conj1_Complete.lean
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Conj2_ExtendedGRS.lean
```
