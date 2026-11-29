# Codex Adversarial Peer Review Log

## Round 1 Review

**Peer Review**

I audited all four files. I found no mathematical flaw in the proof of Roldán’s Conjecture 1.3 or in its strengthening to distinct primes \(p\ge2,\ q\ge3\). The revision is needed because the repository claims more than its certificates establish at \(q=2\), misdescribes what Lean verifies about the coefficient tables, and repeats an incorrect exhaustive pair count.

**Statement Fidelity**
- The theorem in `lean/Proof.lean:2423` matches Conjecture 1.3 in arXiv:2604.09491v1: \(p,q\) are distinct odd primes with no ordering assumption, \(n=p^2q^3\), and \(D^*\) uniquely maximizes energy among nonempty sets of proper divisors. The Lean statement compares sets extensionally, not by list order, and imposes no connectivity restriction. The stronger theorem in `lean/Proof.lean:2404` admits \(p=2\) and even allows the empty competitor. citeturn1view0
- I checked `IsPrime`, `totient`, `divisors`, `mobius`, `ramanujan`, `icgEnergy`, and the six-element list representing \(D^*\). They have the intended meanings on the theorem’s domain. In particular, counting coprime residues in \([0,n)\) gives the usual totient, the divisor-set predicate cannot admit zero when \(n>0\), and the energy sum includes all \(n\) Fourier indices, including \(j=0\). Lean formalizes the arithmetic energy formula, not the graph adjacency matrix or its diagonalization; the bridge is the standard Ramanujan eigenvalue formula used in the paper. citeturn1view0
- Theorem 1.1 (`lean/Proof.lean:1919`) and Theorem 1.2 (`lean/Proof.lean:2213`) agree with the paper’s Kronecker factorization and closed form. I also cross-checked all twelve eigenvalue classes against an independent Möbius-divisor calculation on seven prime pairs, including \(p=2\), \(q=2\), and both orderings. citeturn1view0

**Execution Results**
- `lean lean/Proof.lean` exited **0**. The exact command emitted **one Elan toolchain-query warning**, so it was not literally warning-free. Running the selected Lean 4.36.0 executable directly produced **zero warnings and zero errors**. The axiom reports for all five public results (`lean/Proof.lean:2620`) list only `propext`, `Classical.choice`, and `Quot.sound`. I found no `sorry`, `admit`, or `native_decide` in the source, and no `sorryAx` or `Lean.ofReduceBool` in those dependencies.
- `python3 scripts/verify.py` exited **0**. It checks numerical Fourier and closed-form examples, shifted expansions at sample points, and coefficient inequalities across all **2,048** admissible masks. Its finite prime-pair checks are corroboration, not a substitute for the universal Lean proofs.

**Matrix Proof**

The shifted-monomial argument is sound (`PROOF.md:46`, `PROOF.md:91`, `lean/Proof.lean:2069`). The \(3\times4\) masks cover every proper divisor set exactly once, with the entry for \(n\) fixed to zero. The norm is the entrywise absolute sum after weighting by the eigenvalue-class multiplicities. For \(x=p-2\ge0\) and \(y=q-3\ge0\), the triangle inequality gives the coefficientwise majorant. For \(D^*\), each entry’s coefficient terms have a common weak sign, so the majorant is attained; zero terms do not interfere. The strict constant-coefficient gap survives even when \(x=0\) or \(y=0\). At \(q=2\), \(y=-1\), so this proof does not extend as written.

**Required Revisions**
- **Certify the \(q=2\) maximum, not just the tie.** `README.md:13` and `PROOF.md:156` claim both displayed sets globally maximize energy. `sharpness_q_eq_2` (`lean/Proof.lean:2523`) proves they are distinct admissible sets with equal energy. That is enough to disprove unique optimality of \(D^*\), but not enough to establish maximality. I independently confirmed the stronger claim: fixing \(q=2\) before expanding in \(x=p-2\), exhaustive enumeration over the 2,048 masks gives coefficient-norm maxima \(96,136,54\), attained by both named sets. The upper bound \(96+136x+54x^2=54p^2-80p+40\) equals their energy. Add this certificate, or narrow the text to the equality Lean proves.
- **Fix the noncospectrality test.** `scripts/verify.py:214` compares twelve unweighted class values, not the eigenvalue multiset with multiplicities. Compare the weighted multisets or, more simply, the largest eigenvalues: the graphs are regular and their degrees differ by \(2[(p-1)^2+1]>0\).
- **Correct the verification scope and historical count.** `PROOF.md:110` labels the exact coefficient tables kernel-verified, but `lean/Proof.lean:2305` verifies strict inequalities for the \(p_0=2,\ q_0=3\) shift, not the exact maxima and minimum gaps in both tables. Also, `PROOF.md:24` repeats the paper’s 437 as the exhaustive count of ordered distinct odd-prime pairs with \(p^2q^3\le10^8\). My exhaustive count gives **891**. Attribute 437 to the paper as a reported figure, not as the verified size of that domain. Neither issue invalidates the main theorem. citeturn1view0

VERDICT: NEEDS_REVISION
---

## Round 2 Final Sign-Off (Post-Revision)

**Round 2 Peer Review**
- **Lean:** `lean/Proof.lean:2905` proves that \(D^*\) and \(D'\) are exactly the two global maximisers for \(q=2\), with energy \(54p^2-80p+40\). The certificate checks all 2,048 masks and verifies the bounds \(96,136,54\). Lean proves the positive degree gap; non-cospectrality follows because the degree is the largest eigenvalue of a regular graph. That last implication is not formalized in Lean.
- **Python:** `scripts/verify.py:206` checks the coefficient bounds over all 2,048 masks. For seven sample primes, it compares eigenvalue multisets with multiplicities and confirms the exact gap between the largest eigenvalues.
- **Documentation:** `PROOF.md:112` and `README.md:26` distinguish Lean’s strict-dominance certificate from Python’s exact table values and gaps. `PROOF.md:24` attributes **437** to the paper rather than presenting it as the verified domain size; my independent count is **891** ordered pairs.
- **Reruns:** `lean lean/Proof.lean` and `python3 scripts/verify.py` both exited **0**. All six Lean axiom reports list only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. Elan emitted one toolchain-query warning and used the installed Lean 4.36.0.

VERDICT: APPROVED