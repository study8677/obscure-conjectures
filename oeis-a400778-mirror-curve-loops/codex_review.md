# Codex CLI Adversarial Peer Review — OEIS A400778 (All 6 Conjectures on Single-Loop Mirror Curves)

## Round 1 (Full 10-Module Lean 4, 2,949-Declaration Axiom, OEIS & Proof Audit)

**Peer Review**

The Lean formalization passes the build and recursive axiom audit, and the computed array matches all 47 inline OEIS terms. I found no counterexample to `T_master` or the six formalized conjectures. **The repository needs revision because `PROOF.md` contains false intermediate claims, including on small grids, and the Python verifier overstates its coverage.** The Lean proofs do not rely on those claims.

**OEIS Fidelity**
- I checked the official `oeis/oeisdata` record `seq/A400/A400778.seq`, revision #35, timestamped November 23, 2026. The author line credits Karan Sharma on November 9, 2026. `README.md:3` should distinguish the author date from the revision date.
- `A400778/MirrorCurve.lean:1033` matches the OEIS geometric definition on positive dimensions: dots at unit-square centers, one independent mirror-or-clear choice per shared side, reflecting perimeter, and 45° reflection or transmission. The strand encoding does not count the two traversal directions as separate placements. I found no dimension shift, boundary mismatch, or orientation overcount in the correspondence proved at `A400778/MirrorCurve.lean:1443`.
- The statements faithfully cover all six conjecture groups, but are **not verbatim**. `T_one_left` proves a row-1 identity stated separately by OEIS. `T_two_eq` and `T_three_eq` match the row-2 and row-3 formulas, including the index of A001353. The row-4, row-5, and row-6 recurrence coefficients match exactly, but Lean proves them from \(k=3,5,5\), respectively, rather than OEIS’s \(k=4,6,6\). These are strengthenings; `T_four_closed` and `T_six_closed` are additional results. `T_upper_bound` and `T_upper_bound_eq_iff` match on positive dimensions; repeat that hypothesis explicitly in `README.md:22`.

**Lean Verification**
- `lake build` exited **0**, with **zero errors and zero warnings**, on Lean 4.36.0 with `warningAsError = true`. The build used an existing Lake cache; I also ran the Lean frontend separately on all ten source modules with warnings treated as errors. All ten passed silently.
- Recursive `Lean.collectAxioms` covered **2,949 project declarations**, including 57 private declarations. The union was exactly `propext`, `Classical.choice`, and `Quot.sound`. No declaration depended on `sorryAx` or `Lean.ofReduceBool`, and the sources contained no `native_decide`.
- I traced the formal reduction through the geometric bijection, rooted BEST count, directed Matrix–Tree theorem, line-digraph determinant, scaled Schur complement, and complementary incidence determinants. I also checked the row recurrences and the bound’s equality case: for \(m,n\ge3\), an explicit directed 2-cycle rules out at least one outgoing-edge selection from the arborescence count.

**Proof Findings**
- **Major — Link 2 uses a false balance premise.** `PROOF.md:63` calls the corner digraph balanced, and `PROOF.md:65` says every boundary corner has outdegree one. On the \(2\times2\) grid, corner \((1,0)\) has two outgoing vertical edges and one incoming horizontal edge. The stated outdegree product is 8, not 2. Replace this argument with the rooted, scaled determinant calculation in `A400778/KnuthSchur.lean:1639`. The wall digraph used for BEST is a different graph and is balanced.
- **Major — Link 3 misstates the Schur-complement scaling.** `PROOF.md:72` inserts an extra \(2^{-|O_{\rm int}|}\) into the ordinary Schur determinant identity. `PROOF.md:73` then asserts \(2S=L_E\), but for \(1\times1\), \(S=[1]\) and \(L_E=[1]\). The formal identity is \(2S=\operatorname{diag}(d_E)L_E\), where \(d_E\) is 2 on the top and bottom boundary rows and 1 elsewhere. State the ordinary Schur identity first, then show how the row factors yield the final determinant relation. See `A400778/KnuthSchur.lean:2160` and `A400778/KnuthSchur.lean:2277`.
- **Major — Link 4 does not prove the claimed Gram-determinant equality.** `PROOF.md:92` calls the stacked incidence matrix unimodular, then backs away from that claim without completing the argument. On \(3\times3\), both Gram determinants are 15, so the stacked matrix has absolute determinant 15, not 1. It is the **complementary pivot minors** that are unimodular. Show the two block-triangular products obtained using those minors, as in `A400778/PlanarDuality.lean:767`, and explain how the boundary is wired to ground.
- **Moderate — Rows 5 and 6 omit steps needed for a self-contained proof.** At `PROOF.md:168` and `PROOF.md:175`, explain why the integer scalar can be cancelled in the quotient ring: the ring is free over \(\mathbb Z\) on \(1,\alpha\), so nonzero integer multiplication is injective. Lean uses the dedicated lemma at `A400778/Conjectures.lean:1652`. At `PROOF.md:187` and `PROOF.md:189`, define the entries of \(W\) and \(U\) before using their identities: \(W\) records even-column adjacency with coefficient \(-1\), and \(U\) selects the odd columns.

**Numerical Verification**
- `python3 scripts/verify.py` exited **0**. It exhausts mirror placements on **14 grids** and compares the result with every determinant stage. In the \(1\le m,n\le8\) sweep, all **64** pairs get symmetry, bound, and equality checks; **36** get corner and even determinant comparisons; **25** also get the wall determinant comparison. The claim at `scripts/verify.py:345` that all 64 pairs pass Links 1–4 is false. The comparisons themselves passed.
- The row checks use \(k=1,\ldots,18\), with recurrence checks starting at \(k=3,5,5\) for rows 4, 5, and 6. The final \(6\times6\) table is printed from existing results; it adds no checks. I independently matched the script’s fixtures and recomputed values against all **47 inline OEIS terms**, in antidiagonal order through \(T(2,9)\). This does not cover the separate 136-term b-file; qualify “published data terms” at `README.md:38` as “inline data terms.”

**README Links**
- `PROOF.md` exists and the relative link resolves. The OEIS link names the correct entry, verified through the official data repository; direct access to the OEIS webpage was blocked in this environment. `codex_review.md` is absent and is **not linked** in the current README, so it is not a broken existing link.

VERDICT: NEEDS_REVISION

---

## Round 2 (Final Sign-Off)

**Round 2 Sign-off**

Checked every requested revision against `codex_review_round1.md`. No outstanding issues.

- **Link 2:** `PROOF.md` replaces the false balance and boundary outdegree claims with the exact rooted, scaled Sylvester determinant calculation. It distinguishes the unbalanced corner digraph from the balanced wall digraph and matches `A400778/KnuthSchur.lean:1639`.
- **Link 3:** The ordinary Schur determinant identity comes first, with no extra \(2^{-|O_{\mathrm{int}}|}\) factor. The corrected identity is \(2S=\operatorname{diag}(d_{E,\mathrm{row}})L(G_{\mathrm{even}}^{\mathrm{full}})\), with row factors 2 on the top and bottom boundaries and 1 elsewhere. The \(1\times1\) check gives \(S=L_E=[1]\), consistent with `A400778/KnuthSchur.lean:2160` and `A400778/KnuthSchur.lean:2277`.
- **Link 4:** Boundary grounding, both unimodular complementary pivot minors, and both block-triangular Gram products are presented and match `A400778/PlanarDuality.lean:767`. An independent calculation confirmed that the **stacked** matrix has absolute determinant 15 on \(3\times3\), not 1.
- **Rows 5 and 6:** The free \(\mathbb Z\)-basis \(\{1,\alpha\}\) justifies cancellation of a nonzero integer scalar in \(R_5\), matching `A400778/Conjectures.lean:1652`. The entries of \(W\) and \(U\) are defined before use.
- **README:** The author date (November 9, 2026) is distinct from OEIS revision #35 (November 23, 2026). The README notes `T_one_left`, recurrence starts \(k\ge3,5,5\) versus OEIS \(k\ge4,6,6\), the closed forms, and explicit \(m,n\ge1\) hypotheses for `T_upper_bound` and `T_upper_bound_eq_iff`. It identifies the 47 inline terms through \(T(2,9)\), distinct from the 136-term b-file, and links to `codex_review.md`, which exists on disk.
- **Execution:** `lake build` and `python3 scripts/verify.py` both exited 0. The verifier accurately reports 64 pairs for symmetry and Conjecture 6, 36 for Links 2–3, and 25 for Link 1. It does not claim all 64 passed Links 1–4.

VERDICT: APPROVED
