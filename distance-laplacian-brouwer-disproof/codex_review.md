# Codex Adversarial Peer Review Log

## Round 1 Review

**Peer Review**

Both verification commands exited 0. I found no error in the graph distances, the spectral inequalities, or the infinite-family counterexample argument. The repository nevertheless needs revision: **Lean checks the spectral conclusions conditional on a supplied eigendecomposition, and the Python script does not reproduce every experiment the documentation attributes to it.** I also found an incorrect Wiener-index formula and an incorrect arXiv theorem reference.

I reviewed `README.md`, `DISPROOF.md`, `lean/Disproof.lean`, `scripts/verify_disproof.py`, and `.gitignore`. No files were changed.

**Conjecture Match**
- **Distance signless Laplacian \(D^Q\).** The Alhevaz–Baghipur–Ganie–Pirzada conjecture excludes paths. The broom and lollipop satisfy that restriction; the path result for \(D^Q\) is an auxiliary theorem, **not** a counterexample to the published conjecture. The original abstract and the conjecture statement quoted in the primary follow-up support this distinction. `README.md:24` should make it explicit in the table itself. citeturn0search0turn2search13
- **Distance Laplacian \(D^L\).** The primary follow-up quotes Zhou–Wang–Chai as asking which connected graphs satisfy the inequality for \(2\le r\le n\); I could not independently inspect the full original text. Huang formulates the all-connected conjecture and separately classifies the diameter-two case. Diameter at least three is a property of these new families, **not** a restriction in the original all-connected formulation. Correct the attribution in `README.md:6`. In arXiv v1, Huang’s global diameter-two classification is **Theorem 4.8**; Theorem 4.7 treats orders six and seven. Correct `DISPROOF.md:103` and `scripts/verify_disproof.py:252` if they intend to cite that version. citeturn3search26turn1view1turn5view1

**Lean Audit**
- **Graph definitions and distances pass.** `pathDist_isDist` gives the ordinary path metric. `broomDist_isDist` routes the extra leaf through the degree-three attachment, yielding a non-path tree. `lollipopDist_isDist` takes the shorter route using the path or the added chord, which closes the terminal triangle and makes the graph a non-tree. The diameters are \(n-1,n-2,n-2\), respectively; the relevant theorem ranges give diameter at least three. The tree, cycle, and diameter descriptions follow from the constructions; they are not all separately stated as Lean classification theorems. See `lean/Disproof.lean:1129`, `lean/Disproof.lean:1193`, and `lean/Disproof.lean:1374`.
- **Spectral arguments pass under their stated premises.** `schur_majorization` proves the needed diagonal-subset bound for the largest eigenvalues; it does not need the converse of Schur–Horn. `rayleigh_second_smallest` proves the needed Rayleigh inequality in cross-multiplied form for zero-sum vectors, with the zero mode and its simplicity justified by the row sums and positive pairwise distances. In `DISPROOF.md:40`, attribute the zero eigenvalue to the row sums, not to positive semidefiniteness alone. See `lean/Disproof.lean:721` and `lean/Disproof.lean:868`.
- **Theorem A passes.** The three final declarations prove a strict \(D^L\) violation at \(r=n-2\) in their stated ranges, not just at the orders sampled by Python. The non-path broom and non-tree lollipop are genuine additional families. See `lean/Disproof.lean:2202`, `lean/Disproof.lean:2245`, and `lean/Disproof.lean:2322`.
- **Theorem B passes.** Six final declarations prove strict violations at \(n=3m,\ r=2m\), for both \(D^L\) and \(D^Q\), with \(m\ge3\) for paths and \(m\ge4\) for brooms and lollipops. The cubic growth follows from the exact polynomial arithmetic and the diagonal lower bound; the final declarations are strict inequalities, not asymptotic statements or exact eigensum formulas. See `lean/Disproof.lean:2916`, `lean/Disproof.lean:2925`, `lean/Disproof.lean:2981`, `lean/Disproof.lean:2990`, `lean/Disproof.lean:3046`, and `lean/Disproof.lean:3055`.
- **Required revision: state the formalization boundary.** The final spectral theorems take an ordered orthogonal eigendecomposition as an explicit premise over the repository’s custom `OrdCommRing`. The classical real spectral theorem supplies it mathematically, so this is **not** a counterexample loophole or an extra Lean axiom. But the repository neither instantiates the development over \(\mathbb R\) nor proves the existence bridge in Lean. Add a real-matrix corollary that discharges the premise, or qualify the stand-alone formalization claims in `README.md:3`, `README.md:17`, and `DISPROOF.md:27`. See `lean/Disproof.lean:52` and `lean/Disproof.lean:532`.

**Command Results**
- `lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Disproof.lean` — **exit 0, zero errors, zero warnings.** The 16 `#print axioms` reports list only `propext`, `Classical.choice`, and `Quot.sound`, or subsets of those. None lists `sorryAx` or `Lean.ofReduceBool`; the source audit found no executable `native_decide`, `sorry`, or `admit`.
- `python3 scripts/verify_disproof.py` — **exit 0.** The run reproduced the sampled Theorem A checks, the integer Theorem B diagonal calculations, the numerical Atlas and tree scans, and seven positive rational Ky Fan certificates. The rational certificates are exact **lower bounds** obtained after numerical candidate generation, not exact eigenvalue sums. The script’s numerical sweep is finite; the infinite-family conclusions come from the proofs, not from that sweep.

**Reproducibility Findings**
- **Label exact and numerical results separately.** In Theorem A, the graph distances, Wiener indices, and integer margin expressions are exact, but NumPy’s eigensums are floating-point (`scripts/verify_disproof.py:164`). The script’s characteristic-polynomial checks verify the constant and trace coefficients, not the full polynomials or the listed exact eigensums. In separate checks, I matched all six parity formulas through order 100 and independently factored the four small characteristic polynomials; the documented exact sums \(13+\sqrt5,\ 33,\ 30,\ 28\) agree.
- **Scope the Atlas findings.** The Atlas scan reports the maximizing rank per graph using a \(10^{-9}\) tolerance; it is not an exact certificate for every graph and rank. In particular, “zero violations among 538 two-connected Atlas graphs” is a finite numerical finding, not a theorem about two-connected graphs. See `scripts/verify_disproof.py:133`.
- **Do not attribute unbundled experiments to the script.** `DISPROOF.md:86` overstates what the one-command run reproduces. In separate checks, I reproduced the \(B_{4,2}\) signless gap at \(r=3\) (about \(+1.52384\)), the order-eight comparison, and the cycle scan through order 40. The ladder, theta, 5,000-ear, and simulated-annealing claims remain unreproduced: bundle the generators, parameters, seeds, and checks, or label them as unbundled exploratory findings. The optimized path asymptotic is a separate analytic result, not a Python finding or a stated Lean theorem. See `DISPROOF.md:80`.
- **Correct the cycle bound.** `DISPROOF.md:107` gives \(\lfloor n^3/8\rfloor\) as the exact cycle Wiener index. The exact value is \(W(C_n)=\frac n2\lfloor n^2/4\rfloor\); for example, \(W(C_9)=90\), not \(91\). The bound excludes a path-like Wiener index with leading term \(n^3/6\), but it does not by itself rule out positive spectral excess in a two-connected graph. citeturn4search0

The core counterexamples survive the audit. Approval requires correcting the source attribution and cycle formula, stating exactly what Lean proves, and making the computational claims reproducible or narrowing them to what the supplied script checks.

VERDICT: NEEDS_REVISION
---

## Round 2 Review

**Round 2 Review**
- **Attribution:** `README.md:6` still groups Zhou–Wang–Chai with the authors who stated the all-connected \(D^L\) conjecture. Distinguish Zhou et al.’s question from the conjecture stated by Mushtaq et al. and Huang, as `DISPROOF.md:21` does.
- **Lean boundary:** The explicit `OrdCommRing K` and `EigenDecomp` premise is now documented, along with the fact that the real spectral theorem is not re-proved in Lean. Qualify the broader opening claims in `README.md:3` and `DISPROOF.md:27` to match.
- **Verification coverage:** `README.md:44`, `DISPROOF.md:95`, and `scripts/verify_disproof.py:14` imply broader floating-point coverage than the script provides: paths receive exact diagonal checks only; NumPy eigensum checks cover brooms and lollipops. The Atlas scan also covers \(3\le n\le7\), not all connected graphs with \(n\le7\) (`scripts/verify_disproof.py:245`).
- **Addressed:** The path \(D^Q\) result is labeled auxiliary, brooms and lollipops are identified as genuine non-path counterexamples, Huang’s arXiv v1 Theorem 4.8 is cited, the zero eigenvalue is attributed to zero row sums, the cycle Wiener formula and Plesník caveat are correct, and the exploratory notes are labeled unbundled with a link to `codex_review.md`.

Both `lean +leanprover/lean4:v4.36.0 -DwarningAsError=true lean/Disproof.lean` and `python3 scripts/verify_disproof.py` exited **0**.

VERDICT: NEEDS_REVISION
---

## Round 3 Final Sign-Off

All three Round 2 wording items are resolved:

- `README.md:6` distinguishes Zhou–Wang–Chai’s question from the all-connected conjecture stated by Mushtaq et al. and Huang.
- `README.md:3` states the ordered orthogonal eigendecomposition premise, and `DISPROOF.md:27` explicitly names it as `EigenDecomp`.
- `README.md:44`, `DISPROOF.md:96`, `DISPROOF.md:108`, and `scripts/verify_disproof.py:14` agree: Theorem B’s NumPy eigensum checks cover brooms and lollipops only; paths receive exact diagonal checks only. The Atlas scan covers `3 <= n <= 7`.

No web searches or verification reruns.

VERDICT: APPROVED