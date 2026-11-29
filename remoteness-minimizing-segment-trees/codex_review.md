# Codex CLI Adversarial Peer Review Log

## Round 1

**Peer Review**

The Lean theorem faithfully refutes Conjecture 4.4, and all three numerical counterexamples check out. The repository still needs revision: the written proof in Section 5 omits a real equality case, and the example labels make global minimality claims that the supplied verification does not establish. Neither issue invalidates the formal refutation.

**Required Revisions**

1. **Handle equality in the Section 5 proof.** At `DISPROOF.md:125`, “\(T_3\) does not beat the starlike tree” includes a tie, but the proposition requires a *strictly* better tree. This is not a hypothetical edge case: for \((L_1,L_2,\ell;m)=(10,2,1;5)\) and \((a,b,r)=(2,1,2)\), all-pairs BFS gives \(M(T_1)=M(T_3)=133\), while \(M(T_2(3))=123\). The proposition is repairable: finish immediately only if \(M(T_1)<M(T_3)\). Otherwise \(V_0\le M(T_3)-C(D)\le V_{\rm star}\), so replace `<` with `≤` in (★). In Case 1 this still gives \(W_B(2)-V_2\le -2\ell(L_2+(m-1)\ell)<0\). Cases 2 and 3 are unchanged. I checked the starring step for the three-branch case and the remaining algebra, including the integer rounding in Case 3. Also label \(V_0,V_2\) as excesses at **pendant leaves attached to** \(b_0,b_2\), not at the branch vertices themselves. The proposition treats exactly three branch vertices; qualify the broader “no counterexample can ever exist” wording or supply the additional reduction. citeturn2view0
2. **Qualify the minimality claims.** `README.md:16`, `DISPROOF.md:109`, and `scripts/verify_disproof.py:229` describe examples as smallest in order or segment count, or minimal in the number of distinct lengths. The enumeration is exhaustive **for each fixed sequence**, not across sequences. Section 5 excludes one multiplicity pattern, not every sequence with at most three distinct lengths. Say “among the three examples reported here,” or provide global lower-bound proofs.

**Definition Audit**

| File | Finding |
|---|---|
| `Remoteness/Graph.lean:181` | The graph is finite, undirected, simple, and labeled by `Fin n`. Walk connectivity plus uniqueness of simple paths is equivalent to the usual tree definition on nonempty graphs. One standalone edge case: `IsTree` admits `Fin 0` vacuously, and the cross-multiplied `RemotenessLt` only represents normalized remoteness when both orders exceed one. Document that domain or enforce it. This is **not** a loophole in the headline theorem: the fixed sequence forces every competitor to have the same order as the witness. |
| `Remoteness/Graph.lean:405` | Transmission sums shortest-path distances to every vertex; including the starting vertex adds zero. The maximum and cross-multiplied comparison match the paper’s remoteness on the relevant domain. |
| `Remoteness/Segment.lean:585` | A branch vertex has degree at least 3. A segment is a positive-length simple path whose internal vertices have degree 2 and whose endpoints do not. `HasSegmentSequence` requires exact edge coverage and preserves length multiplicities; sorting changes presentation only. No shortening, omission, or duplicate coverage can change the sequence. |
| `Remoteness/ChainTree.lean:922` | The witness construction proves treehood, exactly three branch vertices, the claimed segment sequence, and the exact maximum transmission. Those properties are proved for the constructed graph, not assumed. |
| `Remoteness/Disproof.lean:645` | Starlike and two-branch competitors are represented by branch counts 1 and 2, with no maximum-degree restriction. The theorem quantifies over **every** tree with the same sequence and at most two branch vertices. One strictly better witness rules out all the conjecture’s proposed minimizers; the witness need not itself be proved globally optimal. The formal statement is not weakened. |
| `Remoteness.lean:1` | The root module imports all four implementation modules, including the refutation. |

I checked these definitions and the theorem against the paper’s definitions and Conjecture 4.4. The only definition-domain mismatch I found is the standalone degenerate-order case above. citeturn1view0turn2view0

**Verification Results**

- `lake build` exited **0** with zero errors and zero warnings. Separately, `lake env lean -DwarningAsError=true` exited **0** for each of the five Lean files, with no diagnostics.
- The Lean source contains no `sorry`, `admit`, or `native_decide`. A compiled dependency audit of **all 1,082 repository declarations** found no `sorryAx` or `Lean.ofReduceBool`. The only axioms were `propext`, `Classical.choice`, and `Quot.sound`; `#print axioms` confirmed the same for all four disproof theorems.
- `python3 scripts/verify_disproof.py` exited **0**. The script cross-checks witness transmissions by BFS and rerooting. I independently enumerated the two-branch splits using exact closed-form transmission arithmetic and reproduced the minima. The Python script does not prove Section 5; that proof was checked separately.

| Order \(n\) | Two-branch configurations | Starlike \(M\) | Best two-branch \(M\) | Witness \(M\) | Margin in \(M\) |
|---:|---:|---:|---:|---:|---:|
| 125 | 522 | 5,457 | 5,270 | 5,268 | **2** |
| 211 | 106 | 19,811 | 19,374 | 19,373 | **1** |
| 580 | 113 | 157,476 | 157,046 | 157,045 | **1** |

The margins are in maximum transmission; the corresponding remoteness margins are \(2/124\), \(1/210\), and \(1/579\). The order-580 minimum is attained by two different two-branch splits; the script reports one.

VERDICT: NEEDS_REVISION
---

## Round 2

The only remaining blocker is a broken README link. `README.md:20` links to `codex_review.md`, but the checkout contains only `codex_review_round1.md`. Add the intended report at `codex_review.md`, or point the link to the Round 1 report if that’s the intended target.

- **Section 5 passes.** `DISPROOF.md:125` correctly identifies \(V_0\) and \(V_2\) as excesses at pendant leaves. The proof exits early only if \(M(T_1)<M(T_3)\), uses \(\le\) in (★), and still obtains a strictly negative bound in Case 1. The proposition is limited to three-branch trees with the stated multiplicity pattern.
- **Minimality wording passes.** `README.md:14`, `DISPROOF.md:107`, and `scripts/verify_disproof.py:229` qualify the comparisons as among the reported examples and scope exhaustiveness to each fixed segment sequence.
- **Definition documentation passes.** `Remoteness/Graph.lean:181` explains the vacuous `Fin 0` case, and `Remoteness/Graph.lean:415` states that normalized comparison requires both orders to be at least two.
- **Verification passes.** `lake build`, both `lake env lean -DwarningAsError=true` checks, and `python3 scripts/verify_disproof.py` exited **0** with no warnings. Python confirmed strict transmission margins of **2, 1, and 1**.
- **Axiom audit passes.** All **1,082** compiled repository declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` or `Lean.ofReduceBool` dependencies and no `native_decide` occurrences in the Lean source.

VERDICT: NEEDS_REVISION
---

## Round 3

`README.md:20` now resolves to `codex_review.md:1` in the project directory. The file contains both review logs, each ending with its original verdict.

The link works locally, but Git currently reports the project directory as untracked from the enclosing repository. No web searches or Lean/Python reruns were performed.

VERDICT: APPROVED