# Codex Adversarial Peer Review Log

## Round 1 Review

The core graph theorem is sound: Lean compiles, and I found no loophole in the definitions, upper bound, or witness construction. **The repository does not, however, formally verify all six OEIS statements as written.** It proves Ji’s arithmetic identity but not the binary-tree counting statement that the identity is meant to express. citeturn5search2

**Required Revisions**
- **Ji’s counting statement is missing.** `lean/OEISA182220.lean:926` proves \(a(n+1)=n-\lfloor\log_2 n\rfloor\), but defines neither binary trees nor the set of their possible heights. `PROOF.md:147` derives the same arithmetic expression without proving that it counts those heights. `README.md:3` and `PROOF.md:127` should distinguish the arithmetic result from the full OEIS statement unless the missing theorem is added. The Python check at `scripts/verify_small.py:219` does not close that gap. citeturn5search2
- **The missing argument is short.** For an \(n\)-node rooted binary tree with at most two children per node and height \(h\) measured in edges, \(h+1\le n\le 2^{h+1}-1\). Conversely, start with a height-\(h\) path inside a perfect binary tree of height \(h\), and add missing children of included vertices until there are \(n\) nodes. This realizes every height from \(\lfloor\log_2 n\rfloor\) through \(n-1\), inclusive. The claimed count is true; it just isn’t proved in the repository.
- **Correct the bibliography.** The article cited at `PROOF.md:165` appears on pages **787–791**, not 305–315. Its DOI is `10.1016/j.ipl.2011.05.014`. citeturn5search0

**Definitions And Proof**
- `lean/OEISA182220.lean:15` models a loopless simple digraph on `Fin n`. `IsAcyclic` excludes nonempty closed directed walks; `IsExtensional` requires distinct **out-neighborhoods**. The Boolean `isSource` tests zero **indegree**, and `sourceCount` counts each source once. The support theorem at `lean/OEISA182220.lean:724` characterizes exactly the positive entries of A182162, not their multiplicities; the maximum theorem at `lean/OEISA182220.lean:749` includes attainment. The `n=0` totalization is outside the OEIS claim. citeturn5search2turn1search0
- **Upper bound:** A nonempty finite DAG has a source: otherwise following predecessors eventually repeats a vertex. Every outgoing row is a subset of the \(r=n-k\) non-sources, so extensionality gives \(n\le 2^r\). For \(n\ge2\), \(2^{\lfloor\log_2(n-1)\rfloor}\le n-1<n\le2^r\) gives the required bound on \(k\). The singleton is handled separately.
- **Lower bound:** The construction at `PROOF.md:77` reserves the distinct masks \(2^i-1\) for \(0\le i\le r\). The first source’s mask hits every non-source; all arcs point to lower-indexed vertices, and no arc enters a source. There are \(2^r-(r+1)\ge k-1\) unused masks for the other sources, so the count is exact. For \(n=1,2,3,4,5\), the realizable source counts are respectively \(\{1\},\{1\},\{1\},\{1,2\},\{1,2\}\). At \(n=5,k=2\), \(r=3\) and the masks `[0,1,3,7,6]` work; \(k=3\) would require \(5\le 2^2\).

**Formula Checks**
- **Karttunen:** The shifted floor-log formula is correct. The A083058 restatement is valid only for \(n\ge3\); extending it to \(n=2\) would give 2 instead of 1. Lean verifies the logarithmic version, not a separate bridge to A083058. citeturn5search2turn2view0turn3search1
- **Hurt:** Exactly \(\lfloor\log_2(n-1)\rfloor\) quotients in the stated sum are nonzero for \(n\ge2\); the singleton is separate. citeturn5search2
- **Barry:** The shifted powers run over \(k=0,\ldots,n-2\); the sum is empty at \(n=1\). citeturn5search2
- **Ji:** The index shift and arithmetic are correct; the tree-count equivalence is missing, as noted above. citeturn5search2
- **Pol:** The interval \([0,n-1]\) is correct, and zero is counted as a nonpower. citeturn5search2
- **Krivilev:** The ceiling-minus-floor sum counts positive nonpowers through \(n-1\); the extra 1 counts zero. The aggregate natural-number subtraction does not truncate. citeturn5search2turn1search2turn1search3

**Reproduction**
- `lean lean/OEISA182220.lean` exited **0** under Lean 4.36.0. The reported theorem dependencies were limited to `propext`, `Quot.sound`, and `Classical.choice`: no `sorryAx` or `Lean.ofReduceBool`. The source contains no `native_decide` or custom axiom declarations. `lean/lakefile.toml:1` declares a dependency-free library.
- `python3 scripts/verify_small.py` exited **0**. It exhaustively checks labeled digraphs through \(n=4\), checks recurrence support through \(n=30\), and tests 643 construction cases through \(n=40\). The recurrence check is not a comparison against every published A182162 entry through \(n=30\). My separate exhaustive check at \(n=5\) found 8,160 labeled graphs with one source and 2,400 with two, matching A182162. citeturn1search0

VERDICT: NEEDS_REVISION
---

## Round 2 Final Sign-Off (Post-Revision)

**Round 2 Review**

All required Round 1 revisions are addressed. No blocking findings.

- **Lean formalization:** `BinTree`, `size`, and `height` use node count and edge height. `isRealizableBinTreeHeight_iff` proves that the attainable heights for `n ≥ 1` are exactly `⌊log₂ n⌋` through `n − 1`, and `a182220_ji_binTree_heights` counts those heights, not just an equivalent arithmetic expression. See `lean/OEISA182220.lean:937`, `lean/OEISA182220.lean:1040`, and `lean/OEISA182220.lean:1073`.
- **Proof and references:** `PROOF.md:145` gives the bounds, construction, and count; `README.md:69` accurately describes what Lean proves. The bibliography at `PROOF.md:175` matches Round 1: pages **787–791**, DOI `10.1016/j.ipl.2011.05.014`. `PROOF.md:132` and `README.md:18` correctly distinguish Karttunen’s A083058 identity (`n ≥ 3`) from the logarithmic form (`n ≥ 2`).
- **Lean check:** `lean lean/OEISA182220.lean` exited **0**. The axiom audit found no `sorryAx`; the only reported axioms were `propext`, `Classical.choice`, and `Quot.sound`.
- **Python check:** `python3 scripts/verify_small.py` exited **0**. It verified the exact attainable height sets for `n = 1..20` and all **1,587** explicit constructions for `n = 1..60`.

VERDICT: APPROVED