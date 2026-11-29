# Codex Adversarial Peer Review Log

## Round 1 Review

**Review Summary**

Theorem 1’s argument covers all four Kraus ranks after a one-line determinant correction. Theorem 2’s exact certificates support the claimed counterexample: the unrestricted midpoint maximum is \(1/16\), and an explicit endpoint input achieves \(1/15\). Both verification commands exited successfully. **Revision is required** because the documentation presents restricted-family calculations as unrestricted asymptotics and floating-point checks as rigorous certificates.

I reviewed all four requested files and `.gitignore`. The paper under review is Masajada, Fellous-Asiani, and Streltsov, *Physical Review A* **113**, 052414. citeturn0search0

**Theorem 1**
- **Case A — full rank or no product vector in the kernel.** The compact set of unit product vectors gives a strictly positive minimum expectation \(\delta\). If \(r,s\) are the largest singular values of the two filters, the trace objective is at least \(\delta r^2s^2\); since both determinants are one, \(r,s\ge1\). This bounds both filters on each sublevel, which is closed and therefore compact. Independent traceless Hermitian variations force both marginals to be proportional to \(I_2\). The signed SVD puts both rotations in \(SO(3)\), absorbing reflections into the signed diagonal, so both lift to \(SU(2)\) even when \(\det T<0\) or \(T\) is singular. `PROOF.md:57`
- **Case B — rank three with a product kernel.** The inverse-adjoint filter action aligns the kernel with \(|00\rangle\). The active \(3\times3\) block is positive definite, so its principal \(2\times2\) block is invertible and the Schur complement \(r\) is strictly positive. The triangular congruence has the correct signs and conjugations. If \(d=0\), the resulting matrix is diagonal and separable, so the phase choice should be made after excluding that case. The X-matrix SWAP identity is correct, but its displayed \(X\) has **determinant \(-1\), not \(+1\)**. Use \(iX\), which induces the same congruence, or state that \(X\in GL(2,\mathbb C)\), which is all the master argument needs. `PROOF.md:89` `PROOF.md:95` `PROOF.md:102`
- **Case C — rank two.** The homogeneous determinant pencil handles roots at infinity. If it vanishes identically, every nonzero support vector is a product, and the spectral decomposition is separable. Two distinct projective roots give product vectors that cannot share either local factor; the support therefore filters into \(\operatorname{span}\{|00\rangle,|11\rangle\}\). For a double root, putting \(M_1=E_{00}\) gives the pencil \(\alpha\beta d+\beta^2(ad-bc)\), so \(d=0\) and \(bc\ne0\). Subtracting the \(E_{00}\) component and rescaling gives the claimed symmetric support. `PROOF.md:109`
- **Case D and final step.** An entangled rank-one vector has an invertible coefficient matrix and filters to a Bell vector; a product vector is already separable. The master SWAP algebra is valid with the Kraus-transpose map, which is CP and need not be TP. The entanglement-breaking branch follows from measure-and-prepare form. In the filtered branch, \(\sigma\succeq0\) and \(c=\operatorname{Tr}\sigma>0\), since \(c=0\) would force \(\sigma=0\) and hence \(\Omega=0\). Normalization is legitimate, and the local CP congruence preserves the separable cone without requiring trace preservation. `PROOF.md:44` `PROOF.md:124` `PROOF.md:132`

**Theorem 2**
- **Midpoint encoding and SOS.** `chan4` is exactly \(4\Lambda\); `midOut16` applies it on both qubits, and the partial transpose swaps the second-qubit row and column bits. I independently reconstructed all 256 entries of `M32` in exact integer arithmetic and found no mismatch. The 21 terms are positive-weight complex modulus squares. The Lean inequality is \(32q+2\|\psi\|^2\|\varphi\|^2\ge0\), with \(q\) the unscaled physical partial-transpose quadratic form. `lean/Verify.lean:708` `lean/Verify.lean:726` `lean/Verify.lean:776` `lean/Verify.lean:919`
- **Unrestricted maximum.** Linearity extends the shifted positive-semidefinite bound from pure to mixed inputs. A two-qubit partial transpose is nonnegative on product vectors, and any two-dimensional subspace contains a product vector by the homogeneous determinant argument. Thus there is at most one negative eigenvalue, so the Rayleigh bound controls negativity, not merely the smallest eigenvalue. The input \((2,0,0,1)/\sqrt5\) attains \(1/16\): its relevant block has diagonal \(3/80\) and off-diagonal \(1/10\).
- **Endpoint witness.** `endpoint_exact_witness` uses \(s^2=11\) with input and test vectors each of squared norm \(15\). Dividing the exact quadratic identity by the two squared norms and the channel scale \(16\) gives \(-1/15\). Direct diagonalization confirms that this witness has negativity exactly \(1/15\). This proves the optimized endpoint is **at least** \(1/15\), not that its global maximum equals \(1/15\). The certified separation is at least \(1/240\). `lean/Verify.lean:999`

**Reproducibility**
- `lean lean/Verify.lean` exited **0**. Elan printed a release-query fallback notice, but Lean emitted no compiler warnings; running the pinned Lean 4.36.0 binary directly also exited **0** with no warnings. All 15 axiom reports were axiom-free or used only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx`, no `Lean.ofReduceBool`, and no use of `native_decide`.
- `python3 scripts/verify_all.py` exited **0** with `ALL CHECKS PASSED!`. The exact integer decomposition and positive-weight checks passed. The maximum floating residuals were \(1.328\times10^{-12}\) for 100 rank-four samples, \(1.621\times10^{-14}\) for 20 synthetic rank-three samples, and \(2.274\times10^{-13}\) for 50 SOS evaluations. These results do not verify claims the script does not test.

**Required Revisions**
- **Relabel the asymptotic ratio.** Both formulas optimize over the aligned \(|00\rangle,|11\rangle\) family. Each is a lower bound on its corresponding unrestricted optimum; their quotient is not a bound on the unrestricted ratio. State the restricted-family result or prove matching unrestricted asymptotics. `README.md:20` `PROOF.md:178` `PROOF.md:229`
- **Distinguish numerical evidence from certification.** The floating-point SDP has no exact or interval feasibility validation, the distinct-channel endpoint search is a grid over aligned inputs, and finite parameter sweeps do not establish a fixed-\(\gamma\) limit. Replace “certified” for these results or supply rigorous certificates. `README.md:38` `PROOF.md:180` `PROOF.md:213` `scripts/verify_all.py:375`
- **Correct coverage and formal-proof labels.** The script checks 100 rank-four CPTP samples and 20 synthetic rank-three PSD matrices, not “120+ rank 2–4 channels.” The reported concurrence and Conjectures 6 and 8 checks are not reproducible from the checked-in files; provide the evidence or label it external. Lean verifies algebraic identities and quadratic inequalities; the normal-form classification and the translation to physical negativity are analytical. Also correct the family’s Kraus rank at \(\eta=\sqrt{1-\gamma}\), where the third Kraus operator vanishes. `README.md:23` `PROOF.md:163` `PROOF.md:225` `PROOF.md:227`

VERDICT: NEEDS_REVISION
---

## Round 2 Review

**Round 2 review**

- **Addressed:** The asymptotic ratio is explicitly restricted to the aligned family. The parameter sweeps and Depol–AD aligned-state grid are labeled floating-point evidence, not exact certificates. The sample counts are correct: 100 rank-4 CPTP channels and 20 synthetic rank-3 PSD Choi matrices. The boundary Kraus rank is 2, and Case B correctly gives \(X\in GL(2,\mathbb C)\) with \(\det X=-1\).
- **Still needs revision:** The verification table (`PROOF.md:228`) attaches “numerical validation” to a row listing analytical steps the script does not test, including Case C and separability preservation. Separate those analytical steps from the numerical checks, which cover Cases A and B only.
- **Clarify the SOS check:** `README.md:34` should distinguish the integer matrix comparison from the 50 floating-point SOS evaluations (`scripts/verify_all.py:312`, `scripts/verify_all.py:316`). The universal SOS identity is certified in Lean.
- **Reproduction:** `lean lean/Verify.lean` and `python3 scripts/verify_all.py` both exited **0**.

VERDICT: NEEDS_REVISION
---

## Round 3 Final Sign-Off

Both Round 2 findings are resolved:

- `PROOF.md:228` lists the analytical proof steps separately from `PROOF.md:229`, which limits numerical spot-checks to Cases A and B.
- `README.md:34` distinguishes the exact integer matrix comparison from the 50 floating-point SOS evaluations and identifies Lean as proving the universal SOS identity.

No web searches or test reruns.

VERDICT: APPROVED