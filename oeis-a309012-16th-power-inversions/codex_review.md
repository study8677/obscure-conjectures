# Codex CLI Adversarial Peer Review — OEIS A309012

## Round 1 (Full 7-Module Lean 4, Axiom, Python & Proof Audit)

**Peer Review: OEIS A309012**

The exported Lean theorem matches Sun’s conjecture, and all seven Lean files passed strict checking. The repository still needs revision: `PROOF.md` contains an incorrect polynomial factorization and leaves the central parity argument unfinished. These are defects in the written proof, not in the checked Lean theorem.

**Statement Fidelity**
- `A309012/Basic.lean:13` defines ordinary primality. `A309012/Basic.lean:17` through `A309012/Basic.lean:36` use the canonical residues of \(i^{16}\bmod p\) for \(1\le i\le\lfloor(p-1)/2\rfloor\) and count only pairs \(i<j\) with a **strict** decrease. Ties are not inversions.
- `A309012/Basic.lean:44` and `A309012/Basic.lean:48` count quadratic residues in the required positive range below \(p/4\). For odd primes, the natural-number bounds are equivalent to the strict bounds in the OEIS wording.
- `A309012.lean:41` matches all four clauses of Zhi-Wei Sun’s July 6, 2019 conjecture: even for \(p\equiv1\pmod{16}\) and \(p\equiv3\pmod8\); the specified residue-count parity for \(p\equiv9\pmod{16}\); and the parity of \((p-5)/8\) for \(p\equiv5\pmod8\). No clause is required for \(p\equiv7\pmod8\). The Lean statement also admits \(p=2\), but all its conclusions there are vacuous. The sequence starts at the first prime, \(2\); the OEIS offset `1,5` does not shift that indexing. I found no weakened hypothesis or loophole. citeturn1search0turn1view0

**Build and Numerical Checks**
- Reviewed all 12 requested files, plus `.gitignore` and `lake-manifest.json`. `lake build` exited **0** using the existing build cache. Separate `lake env lean -DwarningAsError=true` invocations for `A309012.lean`, `Basic.lean`, `HalfRangeDiff.lean`, `CaseMod4Eq1.lean`, `PolyRing.lean`, `Chebyshev.lean`, and `CaseMod8Eq3.lean` each exited **0**, with no errors or warnings.
- I enumerated **2,144 declarations** attributed to the seven project modules, including generated declarations, and checked each declaration’s transitive axiom dependencies. The only axioms found were `propext`, `Classical.choice`, and `Quot.sound`; the exported theorem uses exactly those three. No declaration depended on `sorryAx` or `Lean.ofReduceBool`, and no executable `native_decide` use was found.
- `python3 scripts/verify_a309012.py` exited **0**. All **60 terms displayed on OEIS**, through \(p=281\), matched. The prime sweep visited **302 odd primes** through 2,000 and made **224 actual parity comparisons**; the other 78 primes are \(7\bmod8\) and impose no condition. All implemented intermediate assertions passed. I did not verify the separate 1,000-term b-file. citeturn1search0turn1view0
- `README.md:49` and `README.md:80` overstate Python coverage. The script checks selected identities, not every intermediate lemma. In particular, it does not directly assert the master parity formula promised at `scripts/verify_a309012.py:14`, or independently test the half-range, Chebyshev, or Eisenstein arguments. The OEIS term range at `scripts/verify_a309012.py:7` is stale. The README’s strict-check loop should also fail immediately on a failed file, rather than risk returning the last iteration’s status.

**Required Revisions**
- **Blocker — replace the unfinished master parity derivation.** `PROOF.md:101` uses \(X^d-y_b\) with \(y_b=j^{16}\), where the fiber identity needs \(X^d-j^{2d}\). For \(p=29,d=2,j=2\), those constants are \(25\) and \(16\) modulo \(29\), respectively. `PROOF.md:95` contains a drafting aside, and `PROOF.md:106` still has `^?` and an ellipsis. State the missing hypotheses from `A309012/CaseMod4Eq1.lean:639`, including even \(d\ge2\), and prove the sign formula with \(t=(p-1)/(2d)\):
  \[
  (-1)^{N_{16}}\equiv(-1)^{(d/2)t(t+1)/2}(2d)^{(p-1)/4}\pmod p.
  \]
  The reductions with \(d=8,4,2\) then give the \(1\bmod16\), \(9\bmod16\), and \(5\bmod8\) cases, respectively; the \(9\bmod16\) reduction also needs the Williams–Currie congruence.
- **Major — justify the half-range and Williams–Currie steps.** `PROOF.md:55` asserts the effect of grouping into orbits without showing the contribution of each orbit. `PROOF.md:127` omits the key algebra after identifying the Euler-character product. Supply those derivations or cite their exact statements. At `PROOF.md:123`, give a precise locator in Williams and Currie, *Class Numbers and Biquadratic Reciprocity*, DOI `10.4153/CJM-1982-070-x`. I verified the paper’s identity, not the exact location of the quoted congruence. The class-number claim at `PROOF.md:22` likewise needs a precise citation or derivation. citeturn4view0
- **Major — make the \(3\bmod8\) proof self-contained.** The Paley count and product reduction at `PROOF.md:173` agree with Lean. In the Eisenstein argument, state why the class of \(X\) has order \(p\) at `PROOF.md:187`; at `PROOF.md:220`, explicitly use primality of the shifted polynomial rather than relying on a nonzero constant term. The dyadic Chebyshev argument is consistent with the Lean proof, but `PROOF.md:225` should define the coefficient bounds and state the degree bound used to clear denominators. The final evenness theorem is at `A309012/CaseMod8Eq3.lean:2558`.
- **Documentation — add the missing review link.** There is no `codex_review.md` in the audited snapshot and no corresponding README link. When this report is saved as `codex_review.md`, add `[Peer review](codex_review.md)` to `README.md`. No repository files were edited.

VERDICT: NEEDS_REVISION

---

## Round 2 (Post-Revision Verification)

**Round 2 sign-off:** Both automated checks passed, but not all Round 1 revisions are resolved.

- **Master parity:** The derivation now uses \(X^d-w\), matches the hypotheses in `A309012/CaseMod4Eq1.lean:639`, and derives the requested congruence. The \(d=2\) specialization still drops a floor at `PROOF.md:284`: it should read \(k=\lfloor(p-3)/8\rfloor=(p-5)/8\).
- **Half-range and Williams–Currie:** The orbit and Williams–Currie derivations are present, and the unverified class-number claim is gone. But both congruences at `PROOF.md:59` omit a factor of \(\varepsilon_x\) on the right. The unordered-representative argument still works once that is corrected. The citation at `PROOF.md:249` gives the paper and DOI, but not the precise locator Round 1 requested.
- **\(p\equiv3\pmod8\):** The order-\(p\) argument, prime cancellation, and explicit dyadic bounds are present. The evenness reference is correct, but `PROOF.md:513` also assigns line 2558 to `a309012_mod8_eq3`, which is at `A309012/CaseMod8Eq3.lean:3037`.
- **Script and README:** The stale range comment and strict-check loop are fixed, the script directly asserts the master formula, and `codex_review.md` exists and is linked. The reported **302 odd primes / 224 comparisons** are correct, but `README.md:84` does not reproduce the script coverage verbatim.
- **Execution:** `lake build` exited **0** (16 jobs). `python3 scripts/verify_a309012.py` exited **0**, verifying all 60 displayed terms, 224 parity comparisons, and 147 master-formula cases.

VERDICT: NEEDS_REVISION

---

## Round 3 (Final Sign-Off)

**Round 3 Sign-off**
- `PROOF.md:57` — Both congruences include the factor \(\varepsilon_x\). The half-range representative removes that sign, and changing \(\varepsilon_x\) only swaps the two members of the unordered pair.
- `PROOF.md:283` — The \(d=2\) specialization correctly gives \(k=\lfloor(p-3)/8\rfloor=(p-5)/8\).
- `PROOF.md:244` and `PROOF.md:502` — Lemma 3.3 is presented as a five-step elementary permutation proof. No Williams–Currie citation remains in `PROOF.md`, `README.md`, or `scripts/verify_a309012.py`.
- `PROOF.md:513` and `PROOF.md:514` — The declarations are listed separately and match `A309012/CaseMod8Eq3.lean:2558` and `A309012/CaseMod8Eq3.lean:3037`, respectively.
- `python3 scripts/verify_a309012.py` exited **0**. `README.md:84` matches the results exactly in coverage and counts: 60 terms, 302 odd primes and 224 comparisons, 147 master-formula primes, and intermediate counts of 44, 20, 25, 25, and 24. The README summarizes the output rather than reproducing stdout verbatim.
- Confirmed `codex_review.md` exists on disk. No web searches or Lean builds were run.

VERDICT: APPROVED
