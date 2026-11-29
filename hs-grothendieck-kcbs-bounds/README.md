# Rank-One KCBS Pentagon Bound in Arbitrary Dimension (Wu, arXiv:2611.24604v1)

Complete algebraic proof and **standalone pure Lean 4** formalization resolving the **rank-one arbitrary-dimension case of Conjecture 2** from Shengjun Wu (*"Measurement-order dependence bounds uncertainty, contextuality, steering, and Bell nonlocality"*, [arXiv:2611.24604v1](https://arxiv.org/abs/2611.24604), Nov 18, 2026), together with structural notes and reproducible finite-sample numerical sanity checks for the remaining open cases.

## Scope

- **Resolved:** The **rank-one projector case** of Wu's v1 Conjecture 2 in arbitrary (finite or infinite) Hilbert space dimension, extending the single-index estimate in Eq. (27) of Theorem 10 beyond $\mathbb{C}^3$ (not every qutrit identity of Theorem 10).
- **Still Open (Not Resolved Here):** **Arbitrary higher-rank projectors** ($\operatorname{rank}(P_i) \ge 2$) in Conjecture 2 and **Open Problem Eq. (20)** (the Hilbert–Schmidt Grothendieck inequality for $n, m \ge 4$) remain open.

## Key Resolved Theorem

**Theorem (`wu_conjecture_2_rank_one` & `kcbs_pentagon_single_index_bound`):**
Let $\mathcal{H}$ be **any** complex inner product space (of arbitrary finite or infinite dimension), and let $P_i = |v_i\rangle\langle v_i|$ ($i \in \mathbb{Z}/5\mathbb{Z}$) be five rank-one orthogonal projectors with $P_i P_{i+1} = 0$. Let $z_i = |\langle v_i, v_{i+2} \rangle|^2$ and $\mathcal{T}_i = \|[P_i, P_{i+2}]\|_{\mathrm{op}} = \sqrt{z_i(1 - z_i)}$.

If $k \in \mathbb{Z}/5\mathbb{Z}$ minimizes the chord overlap ($z_k = \min_j z_j$), then for every unit state $\psi \in \mathcal{H}$:
$$\left\langle \psi \middle| \sum_{i=0}^4 P_i \middle| \psi \right\rangle - 2 \;\le\; \mathcal{T}_{k+2}\,\mathcal{T}_{k+3} \;\le\; \max_{i \in \mathbb{Z}/5\mathbb{Z}} \mathcal{T}_i\,\mathcal{T}_{i+1}.$$

**Sharpness (`wu_conjecture_2_rank_one_sharp` & `kcbs_optimum_equality`):**
Equality is attained in $\mathbb{C}^3$ by the standard real KCBS pentagon (azimuths $4\pi j/5$, height $5^{-1/4}$) and state $\psi = e_3$, where every chord overlap equals $z_i = (3 - \sqrt{5})/2$ and both sides equal $\sqrt{5} - 2$. Both the scalar identity (`kcbs_optimum_equality`) and the explicit 3D vector-and-state witness (`wu_conjecture_2_rank_one_sharp` in `Vec3 K`) are formally verified in Lean 4.

Proof outline:
1. A two-line Cauchy–Schwarz proof of the five generalized *pentagramma mirificum* $4 \times 4$ minor inequalities $(1 - x_m)(1 - x_{m+2}) - x_{m+1} \ge 0$;
2. An exact 4-step Cholesky sum-of-squares decomposition of $\lambda I - H_0$, where $H_0$ is the symmetric $5 \times 5$ **weighted adjacency matrix** of the 5-star cycle (zero diagonal, cyclic edge weights $a_{j+1} = |\langle u_j, u_{j+1} \rangle|$; not the Gram matrix);
3. An AM–GM linearization and 2D quadrilateral triangulation reducing $p(1 + T) \ge 0$ to four elementary vertex inequalities.

## Machine Verification (Lean 4)

The rank-one proof and explicit 3D sharpness witness are formalized in standalone pure **Lean 4.36.0** ([`lean/Verify.lean`](lean/Verify.lean)) with **zero external dependencies**, **zero `sorry`**, **zero `native_decide`**, and only the standard Lean kernel axioms `[propext, Classical.choice, Quot.sound]`:

```bash
lean -DwarningAsError=true lean/Verify.lean
```

Note on interface bridge: `lean/Verify.lean` defines self-contained `RealSqrtField` and `ComplexInnerSpace` interfaces rather than depending on an external operator-theory library. Choosing a unit generator $v_i \in \operatorname{ran}(P_i)$ for each rank-one orthogonal projector turns $P_i P_{i+1} = 0$ into $\langle v_i, v_{i+1} \rangle = 0$; since $\sum_{i=0}^4 P_i$ acts on $\operatorname{span}\{v_0,\dots,v_4\}$ (dimension $\le 5$) and vanishes on its orthogonal complement, no ambient dimension or completeness assumption is required (this standard bridge is mathematical rather than machine-checked).

Verified declarations:
- `PentagonKCBS.rank_one_commutator_norm_sq_le` & `PentagonKCBS.rank_one_commutator_attained`
- `PentagonKCBS.four_vector_minor`
- `PentagonKCBS.five_cycle_char_poly_nonneg`
- `PentagonKCBS.cholesky5_identity` & `PentagonKCBS.five_cycle_quad_nonneg_of_gt_one`
- `PentagonKCBS.kcbs_pentagon_single_index_bound`
- `PentagonKCBS.wu_conjecture_2_rank_one`
- `PentagonKCBS.kcbs_optimum_equality`
- `PentagonKCBS.wu_conjecture_2_rank_one_sharp`

## Numerical Cross-Checks

Run the reproducible deterministic Python script (seed `20261129`) verifying the Cholesky SOS identity, all four quadrilateral vertices, the 3D KCBS witness, 50,000 random complex rank-one pentagons, 360 exact higher-rank pentagons ($d = 5, 6, 7$, including the naive compression obstruction), and finite-sample floating-point LP sanity checks for Eq. (20) on $(4,4)$ and $(5,5)$ ($r = 2, 3$):

```bash
python3 scripts/verify_numerical.py
```

## Documentation & Peer Review

- Complete mathematical proof and open-problem notes: [`PROOF.md`](PROOF.md)
- Adversarial peer review log: [`codex_review.md`](codex_review.md)
