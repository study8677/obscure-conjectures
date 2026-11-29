# Codex CLI Adversarial Peer Review — arXiv:2611.30048v1 Conjectures 1 & 2 (Self-Orthogonal MDS Codes)

## Round 1 (Full Lean 4, Axiom, Literature & Proof Audit)

**Peer Review**

Both Lean files compile cleanly, the recursive axiom audit passes, and the Python verifier exits successfully. **The main problem is theorem coverage, not Lean soundness:** the first Lean file does not prove the advertised classification, and the second encodes the wrong Gram conditions at \(q=3\). I audited all five files in the workspace.

**Literature and Scope**
- **Liu’s conjectures assert nonexistence, not existence.** The statements in `README.md:9` and `README.md:10` match the November 23, 2026 v1 preprint: no \([q+2,3]_q\) Euclidean self-orthogonal MDS code for even \(q\ge4\), and no \([q+1,(q-1)/2]_q\) such code for odd \(q\). The convention is the Euclidean dot product, so a generator matrix must satisfy \(GG^{\mathsf T}=0\), without field conjugation. citeturn1view0turn9view2turn9view3
- **Conjecture 1:** The paper proof plus finite checks support the classification: among even prime powers \(q\ge4\), the codes exist **iff \(q\ge16\)**. This disproves Liu’s conjecture for \(q\ge16\) and confirms its nonexistence claim at \(q=4,8\). The current Lean development does not prove that full result.
- **Conjecture 2:** The paper proof rules out **all extended GRS codes** with the stated parameters for odd prime powers \(q\ge3\). The unconditional cases are all odd primes and \(q=9\), using the classifications below and a direct argument at \(q=3\). The repository does not resolve the hypothetical non-GRS cases over odd nonprime prime powers \(q\ge25\). Thus “resolves the two open conjectures” in `README.md:3` overstates the result. citeturn9view3turn8view4turn6view3
- **Correct the classification citations.** Ball’s normal-rational-curve result is **Theorem 1.8**, also stated in projective form as **Corollary 10.2**, not Theorem 1.2 as cited in `README.md:20`, `PROOF.md:21`, and `PROOF.md:179`. For \(q=9\), the relevant Segre classification is of 10-arcs in \(\mathrm{PG}(3,9)\), since \(k=4\). Give a precise source for the spatial arc theorem at `PROOF.md:180`, not just “Segre (1955).” At \(q=3\), bypass projective classification: every \([4,1]_3\) MDS generator has four nonzero coordinates, and their squares sum to \(4=1\) in \(\mathbb F_3\). In both classification arguments, retain the nonzero column multipliers in the extended GRS representation; arbitrary coordinate scaling does **not** preserve Euclidean self-orthogonality. citeturn8view4turn6view3turn8view0

**Lean Verification**

| Command | Exit | Lean errors | Lean warnings |
|---|---:|---:|---:|
| `lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Conj1_Complete.lean` | 0 | 0 | 0 |
| `lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Conj2_ExtendedGRS.lean` | 0 | 0 | 0 |
| `python3 scripts/verify.py` | 0 | — | — |

I enumerated file-local Lean declarations, including generated declarations, and ran `Lean.collectAxioms` transitively on each: **393** declarations in `lean/Conj1_Complete.lean:1` and **228** in `lean/Conj2_ExtendedGRS.lean:1`. The axiom union in each file was exactly `[propext, Classical.choice, Quot.sound]`. Neither file depends on `sorryAx` or `Lean.ofReduceBool`, and neither invokes `native_decide`. This establishes that Lean checks the statements as written; it does not establish that those statements encode the advertised coding-theory results.

**Blocking Formal Gaps**
- **High — The \(q=3\) Gram encoding is wrong.** At `lean/Conj2_ExtendedGRS.lean:460`, `orth_low` uses `s ≤ qOrder F - 4`. Natural-number subtraction truncates, so at \(q=3\) it wrongly imposes \(S_0=\sum_x v_x^2=0\), while `orth_top` imposes \(S_0=-v_\infty^2\ne0\). The genuine \(k=1\) Gram condition is just \(S_0+v_\infty^2=0\). Thus `no_self_orthogonal_extended_grs` at `lean/Conj2_ExtendedGRS.lean:732` rules out an overconstrained encoding at \(q=3\), not the advertised matrix predicate. Use `s < qOrder F - 3`, prove the bridge from the generator matrix to the moment equations, and add a concrete \(\mathbb F_3\) regression for that bridge. The human proof treats the low-moment range as empty and does not have this bug.
- **High — The \(q=4,8\) Boolean certificates do not prove nonexistence for arbitrary MDS matrices.** The theorems at `lean/Conj1_Complete.lean:1798` and `lean/Conj1_Complete.lean:1826` certify closed computations. Neither proves that an arbitrary normalized bijection occurs in the enumerated lists, nor that an arbitrary \([q+2,3]_q\) MDS generator transports to the checked form. For \(q=8\), the slope predicate also needs a correctness theorem relating it to the determinant condition. The separating quadratic returned by the computation must then be connected to the obstruction at `lean/Conj1_Complete.lean:233`. Those links are absent.
- **High — The infinite-family theorems are conditional.** `thCol_mds` and `thCol_self_orthogonal` prove substantive results at `lean/Conj1_Complete.lean:500` and `lean/Conj1_Complete.lean:798`, but they assume a `TranslationHyperovalField` instance carrying the Frobenius, root exclusion, square-root, enumeration, and power-sum facts used in the proof. These are explicit hypotheses, not hidden Lean axioms. They are mathematically satisfiable for the intended fields: the coprimality condition gives the Frobenius fixed-point property, the trace-one condition gives root exclusion, and standard finite-field identities give the sum laws. However, the file does not construct the instances for every eligible \(m\), connect them to `exists_coprime_exp`, or state and prove the final iff classification.
- **What is established.** The concrete \(q=16\) and \(q=64\) theorems at `lean/Conj1_Complete.lean:1010` and `lean/Conj1_Complete.lean:1673` cover nonzero multipliers, the MDS condition, and the zero Gram matrix. At \(q=64\), Lean uses the slope argument; Python supplies the direct minor enumeration. In the second file, `OddFiniteField` is not an empty abstraction: the \(\mathbb F_7\) and \(\mathbb F_9\) instances at `lean/Conj2_ExtendedGRS.lean:798` and `lean/Conj2_ExtendedGRS.lean:846` demonstrate realizability. The delta identity and quadratic square-set contradiction are substantive; the \(\mathbb F_9\) Lean result is for extended GRS, not a formalization of Segre’s classification.

**Proof Rigor**
- **Supply the frame-normalization argument at `PROOF.md:45`.** Choose four projective columns. Any three are independent, so a projectivity sends the first three to the coordinate points and the fourth to \((1,1,1)\). The line \(X=0\) already contains two points and cannot contain a third. The remaining \(q\) points therefore have representatives \((1,t,f(t))\). The lines through the two points at infinity force both affine coordinates to be injective, hence bijective; the frame gives \(f(0)=0\) and \(f(1)=1\). Invertible row operations and column permutations preserve zero Gram. When normalizing representatives, retain each original nonzero column scale as a multiplier in the Gram sum.
- **State exactly what the certificate needs.** At `PROOF.md:28`, “some weights” describes the existence of a self-orthogonal scaling of fixed representatives. For a *fixed* generator, the weights are the squares of its actual multipliers. At `PROOF.md:47`, the finite checker finds a quadratic that is zero at all but one point and nonzero there. This is enough for the obstruction; the checker does not establish nonsingularity, identify a geometric nucleus, or verify the stronger claim about each nucleus choice.
- **The core algebra checks out.** I found no defect in the coprime-exponent case split, the translation-family determinant and Gram arguments, or the odd-field telescoping and square-set proof. The trace-one requirement is not vacuous: the trace polynomial is nonzero of degree \(2^{m-1}<2^m\), takes values in \(\mathbb F_2\), and therefore takes the value \(1\). Replace “unique non-translation case” in `README.md:16` with “exception to this translation-family construction for \(m\ge5\).” The argument does not classify all possible constructions.

**Python and Links**

| Cases | What `scripts/verify.py` actually verifies |
|---|---|
| \(q=4,8\) | Enumerates \(2!\) and \(6!\) normalized bijections. Finds 1 and 10 hyperovals, respectively, with a separating quadratic for each. At \(q=8\), slope filtering precedes the determinant check on survivors. |
| \(q=16,32,64\) | Checks nonzero multipliers, zero Gram matrices, and all **816**, **5,984**, and **45,760** maximal minors, respectively. |
| \(q=128,256,512,1024\) | Checks nonzero multipliers and zero Gram matrices for a selected trace-one parameter in each case; **does not enumerate minors**. |
| Odd \(q=3,5,7,9,11,13\) | Checks the delta identity on all field-element pairs and rules out quadratics with nonzero square leading coefficient that take only nonzero square values. Does not enumerate MDS codes or verify the external classifications. |

`README.md:25` should distinguish these different levels of coverage. The `scripts/verify.py:21` docstring mentions \(\mathbb F_{25}\), but the loops at `scripts/verify.py:251` and `scripts/verify.py:263` omit it. All four local links at `README.md:24` through `README.md:27` resolve. There is no `codex_review.md` in the workspace and no README link to it, so there is no dangling link to that filename.

**Required for Approval**
- Fix the \(q=3\) encoding and prove the matrix-to-moment bridge.
- Close the \(q=4,8\) normalization and certificate gaps and instantiate the infinite family, or label the Lean work as a **partial formalization** rather than a complete classification.
- Narrow the README’s resolution claim and correct the citations, normalization argument, and verification descriptions.

VERDICT: NEEDS_REVISION

---

## Round 2 (Final Sign-Off)

**Round 2 Sign-off**
- **Lean builds and axiom audit:** Both requested Lean v4.36.0 commands exited 0 with `-DwarningAsError=true`, with zero errors and warnings. The recursive audit covered all 393 file-local declarations in `lean/Conj1_Complete.lean` and all 320 in `lean/Conj2_ExtendedGRS.lean`. Only `propext`, `Classical.choice`, and `Quot.sound` were used; no `sorryAx`, `native_decide`, or `Lean.ofReduceBool` dependencies were found.
- **Matrix bridge and GF(3):** `orth_low` uses `s < qOrder F - 3`, which is vacuous at \(q=3\). `ExtendedGRSMatrixSO` encodes the full Gram condition with nonzero multipliers, and `extendedGRSMatrixSO_to_moments` derives the required moments from its entries before `no_self_orthogonal_extended_grs_matrix` rules it out. The concrete GF(3) regressions check the empty low range, the single Gram equation, and nonexistence.
- **Scope and proof:** `README.md:20` and `PROOF.md:21` distinguish the partial Lean formalization from the handwritten \(q=4,8\) normalization and exhaustiveness bridge, the general `TranslationHyperovalField` instantiation, and the Ball/Segre classifications. Conjecture 1 is classified by existence iff \(q\ge16\) in the stated even-field range. Conjecture 2 rules out extended GRS codes for every odd \(q\ge3\), hence all relevant MDS codes for odd primes and \(q=9\); only non-GRS cases at odd nonprime prime powers \(q\ge25\) remain open.
- **Round 1 documentation fixes:** Verified the Ball theorem and corollary references, the full Segre spatial-arc citation, the direct \(q=3\) argument retaining multipliers, Lemma 1.2’s frame normalization, the distinction between actual squared multipliers and existence of weights, the separating-quadratic checker’s scope, the trace-one existence argument, and the revised translation-family exception wording. The README link to `codex_review.md` resolves.
- **Python:** `python3 scripts/verify.py` exited 0. The stale \(\mathbb F_{25}\) docstring mention is gone. `README.md:26` correctly distinguishes normalized exhaustive checks at \(q=4,8\), full minor checks at \(q=16,32,64\), multiplier and Gram checks only at \(q=128,256,512,1024\), and algebraic checks—not MDS-code enumeration—at \(q=3,5,7,9,11,13\).

VERDICT: APPROVED
