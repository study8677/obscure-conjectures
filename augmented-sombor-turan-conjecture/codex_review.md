# Codex CLI Adversarial Peer Review Log

## Round 1

**Peer Review**

Both verification commands passed, and I found no gap in the Lean theorem for the corrected ASO formula on its stated domain. The repository nevertheless needs revision: `PROOF.md` uses a false inequality in a boundary case of the balancing argument, and `README.md` states a real-valued formula that is undefined for some inputs it claims to cover.

**Formal Fidelity**
- `SimpleGraph` represents finite, undirected, loopless simple graphs; `NoIsolatedEdge` excludes exactly the edges whose two endpoints have degree one, not isolated vertices. `ASO` counts each undirected edge once via half the ordered sum. These choices match the ordinary real-valued ASO wherever it is defined: a \(K_2\) component would give a zero denominator. `lean/Proof.lean:2515`, `lean/Proof.lean:2533`, `lean/Proof.lean:2638`. citeturn2view0turn2view1
- `IsKPartite` is proper \(k\)-colorability with empty classes allowed. `IsTuranGraph` requires all cross-class edges and balanced class sizes, which characterizes the Turán isomorphism type. Both headline theorems retain the equality **if and only if**. The stated domain \(n\ge3,\ k\ge2\) is not literally the paper’s unqualified wording: \(k=1\) is a separate, trivial edgeless case, and for \(n=2,\ k\ge2\) the Turán comparator is \(K_2\), whose ordinary ASO is undefined. Empty classes make the theorem meaningful even for \(k>n\). I found no hidden weakening on the stated domain. `lean/Proof.lean:3172`, `lean/Proof.lean:3195`, `lean/Proof.lean:4381`, `lean/Proof.lean:4427`. citeturn2view1
- **`OrdSqrtField K` is cleanly documented.** It is an abstract linearly ordered commutative field with nonnegative square roots of nonnegative elements. \(\mathbb R\) is a mathematical instance; the standalone development neither constructs \(\mathbb R\) nor claims to supply a Lean instance for it. The field and square-root laws are explicit hypotheses, not additional global axioms. `lean/Proof.lean:19`, `lean/Proof.lean:35`.

**Verification Results**
- `lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Proof.lean` exited **0**, with no errors or warnings. Separate `#print axioms` checks for both headline theorems, the formula theorem, strict edge addition, and balancing reported only `propext`, `Classical.choice`, and `Quot.sound`. The source and dependency checks found no `sorryAx`, `native_decide`, or `Lean.ofReduceBool`. I also reviewed `lean/lakefile.toml:1`, `lean/lake-manifest.json:1`, `lean/lean-toolchain:1`, and `.gitignore:1`; the Lake configuration adds no package dependencies.
- `python3 scripts/verify.py` exited **0**. It checked 893 formula pairs, 32,902 graphs on 3–6 vertices, 622,184 balancing steps, and six exact polynomial certificates; the lemma grids and 2,000 random cases also passed. The polynomial checks are exact. The floating-point and finite enumerations are corroboration, not verification of every statement in the Markdown.
- **Both printed formula errors are real.** In the mixed-class term, replace \(n-2\) under the radical with \(2n-2q-3\). In the final term, replace the denominator \(n-q-1\) with \(\sqrt{n-q-1}\). Degree-pair counting independently confirms both corrections: \(T_5(3)=K_{2,2,1}\) gives \(4\sqrt5+6\sqrt2\), not \(20/\sqrt3+6\sqrt2\); \(T_6(3)=K_{2,2,2}\) gives \(16\sqrt3\), not \(16\). The latter is a counterexample to the *literal printed bound*, even when inactive terms are omitted. `turanASOFormula` and the explicit Lean theorem use the corrected expression. `lean/Proof.lean:4128`, `lean/Proof.lean:4140`. citeturn2view1

**Proof Findings**
- **Major — the written balancing proof drops \(a=b+2\).** `PROOF.md:154` asserts \(v\ge u+1\), but \((n,a,b)=(4,3,1)\) gives \(u=v=2\). The Lean proof does not require this false inequality. A short repair is to put \(S=u+v=2n-a-b\ge n\) and \(D=S-2>0\). Then \(Q_1\ge S^2/2\) and \(P_0\le(a+b)^2/4\le Q_1/2\), so
  \[
  8(Q_1-P_0)^2\ge2Q_1^2\ge S^2Q_1\ge nDQ_1.
  \]
  Strictness in the original comparison comes from \(Q_0-Q_1=2(a-b-1)>0\) and \(P_0>0\). Replace the faulty argument and the inaccurate description of the Lean case split at `PROOF.md:156`. `lean/Proof.lean:1207`.
- **The remaining proof checks out.** Strict edge addition applies when at least one endpoint already has positive degree; it does not justify the first edge out of an edgeless graph. The detailed \(b=0,\ a=n\) star comparison correctly handles that exception, but the summaries should say so. For \(b\ge1\), the telescoping bound at \((a-b-1)\sqrt n/(2\sqrt2)\), the separate zero-external-mass case, and the strictly decreasing sum of squared part sizes support the equality characterization. The six exact checks match the written certificates: three weighted SOS identities on their stated domains and three nonnegative-coefficient checks. Restrict the sum using \(g\) to nonempty external parts, since \(g\) is defined only for \(c\ge1\). `README.md:24`, `PROOF.md:39`, `PROOF.md:115`, `PROOF.md:121`, `PROOF.md:133`, `PROOF.md:220`, `scripts/verify.py:325`.
- **Fix the boundary conventions and run instructions.** `README.md:14` needs the zero-edge-count omission rule from `PROOF.md:20`; otherwise, for example, the expression has an inactive \(0/0\) term at \(n=3,\ k=2\). Lean’s totalized operations make those zero-weight terms vanish. Also, `PROOF.md:12` should distinguish \(k=n\), where \((q,r)=(1,0)\), from \(k>n\), where \((q,r)=(0,n)\). Both give \(K_n\); there is no upper bound on \(k\), so \(k\ge n!\) is covered too. Finally, the README’s command blocks change into `lean/` twice and do not return to the root for Python; use subshells to make the commands runnable in sequence. `README.md:40`, `README.md:43`, `README.md:51`.

VERDICT: NEEDS_REVISION
---

## Round 2

One Round 1 requirement remains unresolved: `README.md:35` links to `codex_review.md`, which is absent from the checkout. Restore that file, or point the link to `codex_review_round1.md` if that is the intended review.

- **Lemma 2a:** `PROOF.md:142` removes the false \(v \ge u+1\) claim and uses \(S=2n-a-b\ge n\), \(D=S-2>0\), \(2P_0\le Q_1\), and \(2Q_1\ge S^2\), matching `lean/Proof.lean:1207`.
- **Edge addition and external sums:** `README.md:18` and `PROOF.md:36` qualify strictness with \(d(u)+d(v)\ge1\), treat the edgeless star comparison separately, and restrict the external sums to nonempty parts.
- **Other documentation fixes:** `README.md:15` states the zero-edge-count omission convention, `PROOF.md:12` distinguishes \(k=n\) from \(k>n\), and the subshells at `README.md:43` and `README.md:46` keep directory changes from affecting subsequent commands.
- **Verification:** `lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Proof.lean` and `python3 scripts/verify.py` both exited `0` with no warnings. All six Python checks passed.

VERDICT: NEEDS_REVISION
---

## Round 3

Verified that `codex_review.md` is present at the repository root and contains the complete Round 1 and Round 2 logs, including both original verdicts. This resolves the sole remaining item at `README.md:35`. No web searches were performed, and neither Lean nor Python was rerun.

VERDICT: APPROVED