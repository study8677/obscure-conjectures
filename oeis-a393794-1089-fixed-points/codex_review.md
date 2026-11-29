# Codex Adversarial Peer Review Log

## Round 1 Review

**Peer Review**

The disproof of OEIS A393794 is sound, and the Fibonacci indexing is correct. The repository needs revision because it overstates what Lean and the Python verifier establish, and the Python generator has a short-length edge-case bug.

**Formal Check**
- The Lean definitions faithfully match the OEIS conjecture. `rev10` reverses decimal digits and drops leading zeros in the result; `T` computes the absolute difference using ordered subtraction before adding its reversal; `a` matches the OEIS formula for \(n\ge1\); and `HasDigits` uses the correct half-open decimal interval for the positive lengths at issue. I found no definition that weakens the conjecture or builds in the counterexample. See `lean/Disproof.lean:28`, `lean/Disproof.lean:41`, `lean/Disproof.lean:50`, and `lean/Disproof.lean:53`. citeturn2search0turn2search2
- `lean lean/Disproof.lean` exited **0**. The five axiom reports at `lean/Disproof.lean:281` list only standard Lean axioms: `propext`, `Classical.choice`, and `Quot.sound`. None depends on `sorryAx` or any nonstandard axiom.
- Lean proves that \(a(n)\) is fixed for \(n\ge1\) and that a distinct fixed point of the same length exists for every \(n\ge5\). The \(n=5\) witnesses are \(108910890\) and \(109999890\). The file does **not** prove that nine digits is the first failure, or prove the Fibonacci count.

**Computational Check**
- `python3 scripts/verify.py` exited **0**. It verified the nine-digit witnesses and checked the explicit family for \(5\le n\le100\).
- An independent exhaustive check confirmed that the only positive fixed points below \(10^9\) are \(10890,\ 109890,\ 1099890,\ 10999890,\ 108910890,\ 109999890\). Rather than scan every integer, I enumerated all possible digit-pair differences at each length. Each absolute difference \(d\) gives just one candidate, \(d+\operatorname{rev}_{10}(d)\), which I checked against the original equation. This confirms minimality and, together with the Lean family, confirms uniqueness exactly for \(n\in\{1,2,3,4\}\).
- `c++ -fsyntax-only scripts/exhaustive_search.cpp` exited **0**. I found no arithmetic or range error in the intended scan. The full build was blocked by the read-only sandbox, so I did not run the C++ binary. The loop includes zero despite the “positive” comment at `scripts/exhaustive_search.cpp:22`. I also reviewed `.gitignore`; no issue found.

**Fibonacci Count**

The count is **exact for the lifted subfamily** \(x=10k\) with \(k>0\) and \(\operatorname{rev}_{10}(k)=9k\). Sloane’s count for \(L\)-digit solutions is \(F_{\lfloor L/2\rfloor-1}\) for \(L\ge4\). Here \(L=n+3\), and the lift is injective, so the count is \(F_{\lfloor(n+1)/2\rfloor}\). For \(n=1,\ldots,7\) this gives **\(1,1,1,1,2,2,3\)**; in particular, \(n=7\) gives \(F_4=3\). Without a converse, this is only a lower bound on the number of *all* fixed points. citeturn3view1

**Required Revisions**
- **Separate proof from computation.** `DISPROOF.md:67`, `lean/Disproof.lean:259`, and `README.md:19` overstate formal coverage. Label minimality as computational unless it is formalized, and replace “zero trust” with the actual axiom-check result.
- **Fix the uniqueness argument.** `DISPROOF.md:59` uses the absence of competing lifted solutions to explain uniqueness among *all* fixed points. That does not follow. Cite the exhaustive check for those four lengths, and narrow the “complete structural characterization” claim in `README.md:11` unless a converse is proved.
- **Fix the verifier.** `generate_a001232(1)` and nonpositive lengths return `[0]`, not valid positive exact-length solutions. See `scripts/verify.py:41` and `scripts/verify.py:48`. Add short-length tests and Fibonacci assertions where `scripts/verify.py:117` currently only prints counts. Rename the witness-only “Minimal” check at `scripts/verify.py:83`, or make it actually test minimality.
- **Fix the missing reference.** `README.md:29` points to `codex_review.md`, which is not in the repository.

**VERDICT: NEEDS_REVISION**
---

## Round 2 Final Sign-Off (Post-Revision)

**Round 2 Review**

All four revisions from `codex_review_round1.md:19` are addressed:

1. **Proof scope:** The docs and Lean file distinguish the formal disproof from computational minimality and report the actual Lean axioms. No checked theorem depends on `sorryAx`.
2. **Uniqueness and counting:** The write-up attributes uniqueness for \(n=1,\ldots,4\) to the exhaustive search. The README limits the exact Fibonacci count to the lifted subfamily.
3. **Python checks:** The generator handles nonpositive and single-digit lengths correctly. Short-length cases and Fibonacci counts are asserted, and the witness check no longer claims to prove minimality.
4. **Review link:** The README link resolves to `codex_review.md`, which matches the Round 1 review.

Both `lean lean/Disproof.lean` and `python3 scripts/verify.py` exited successfully. The C++ source passed a syntax check; a separate exhaustive enumeration reproduced all seven fixed points below \(10^9\).

VERDICT: APPROVED