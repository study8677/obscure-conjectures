# Proof of the Midpoint Qubit Entanglement Distribution Conjecture and Disproof of Its Quantitative Negativity Strengthenings

This document presents self-contained, complete proofs of two complementary results concerning the open conjecture of Piotr Masajada, Marco Fellous-Asiani, and Alexander Streltsov (*Optimizing entanglement distribution via noisy quantum channels*, *Phys. Rev. A* **113**, 052414 (2026); [arXiv:2506.06089](https://arxiv.org/abs/2506.06089)):

1. **Theorem 1 (Resolution of the Main Open Conjecture, Eq. (6) of arXiv:2506.06089 — TRUE):** For **every** pair of single-qubit CPTP channels $\Lambda_1, \Lambda_2$ (of arbitrary Kraus rank $1, 2, 3,$ or $4$, with zero measure-zero exceptions) and **every** intermediate completely positive (not necessarily trace-preserving) filter $\widetilde{\Lambda}$,
   $$\Lambda_2 \circ \widetilde{\Lambda} \circ \Lambda_1 \text{ is not entanglement-breaking (EB)} \implies \Lambda_1 \otimes \Lambda_2 \text{ is not entanglement-annihilating (EA)}.$$
2. **Theorem 2 (Disproof of the Quantitative Negativity Inequality — FALSE):** Replacing qualitative entanglement preservation by maximal output **negativity** $\mathcal{N}(\rho) = \sum_{\lambda < 0} |\lambda|$ (where $\lambda$ are eigenvalues of $\rho^{T_B}$) fails strictly, even for **identical** standard single-qubit $T_1/T_2$ amplitude-damping + dephasing channels $\Lambda_1 = \Lambda_2 = \Lambda_{\gamma,\eta}$. At the rational witness $(\gamma, \eta) = (\frac{1}{4}, \frac{1}{2})$,
   $$\max_{\rho} \mathcal{N}\!\left((\mathrm{id} \otimes \Lambda_{1/4,1/2}^2)(\rho)\right) \;\ge\; \frac{1}{15} \;>\; \frac{1}{16} \;=\; \max_{\rho} \mathcal{N}\!\left((\Lambda_{1/4,1/2} \otimes \Lambda_{1/4,1/2})(\rho)\right),$$
   rigorously certified by an explicit 21-term integer complex sum-of-squares dual SDP certificate formalized in Lean 4 (`lean/Verify.lean`), yielding a certified separation $\max_\rho \mathcal{N}_{\text{end}} - \max_\rho \mathcal{N}_{\text{mid}} \ge \frac{1}{240}$. Moreover, within the aligned input family $|\psi_u\rangle = \sqrt{1-u}|00\rangle + \sqrt{u}|11\rangle$, for every $\gamma \in (0, \frac{2}{3})$ the exact aligned ratio $\mathcal{N}_{\text{end}}^{\text{aligned}}/\mathcal{N}_{\text{mid}}^{\text{aligned}}$ approaches $\frac{4(1-\gamma)}{2-\gamma} \in (1, 2)$ as $\eta \to 0^+$, and floating-point primal-dual SDP evidence at tested parameter points corroborates that the unrestricted midpoint maximum matches the aligned value.

---

## Part I: Complete Proof of Theorem 1 (The Main Qualitative Conjecture)

### Notation and Conventions

Let $M_2(\mathbb{C})$ denote the algebra of $2\times 2$ complex matrices, $|\Phi^+\rangle = |00\rangle + |11\rangle$, and $|\phi^+\rangle = \frac{1}{\sqrt{2}}|\Phi^+\rangle$. For a linear CP map $\Lambda : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ with Kraus representation $\Lambda(\rho) = \sum_{i=1}^r K_i \rho K_i^\dagger$:

- Its (unnormalized) **Choi matrix** is
  $$C_\Lambda := (\mathrm{id} \otimes \Lambda)(|\Phi^+\rangle\langle\Phi^+|) = \sum_{i,j=0}^1 |i\rangle\langle j| \otimes \Lambda(|i\rangle\langle j|) = \sum_{k=1}^r |K_k\rangle\!\rangle\langle\!\langle K_k| \succeq 0,$$
  where $|K\rangle\!\rangle := (\mathrm{id} \otimes K)|\Phi^+\rangle = \sum_{a,b=0}^1 K_{ba} |a\rangle|b\rangle$.
- Its **channel transpose** (Definition II.4 of arXiv:2506.06089) is $\Lambda^T(\rho) := \sum_{i=1}^r K_i^T \rho (K_i^T)^\dagger$, which is independent of the choice of Kraus representation and satisfies:
  1. $(\mathrm{id} \otimes \Lambda)(|\phi^+\rangle\langle\phi^+|) = (\Lambda^T \otimes \mathrm{id})(|\phi^+\rangle\langle\phi^+|)$, since $(\mathrm{id}\otimes K)|\Phi^+\rangle = (K^T\otimes\mathrm{id})|\Phi^+\rangle$.
  2. Its Choi matrix is
     $$C_{\Lambda^T} = S_{\text{swap}}\, C_\Lambda\, S_{\text{swap}},$$
     where $S_{\text{swap}} |a, b\rangle = |b, a\rangle$ is the two-qubit SWAP operator. Indeed, $|K^T\rangle\!\rangle = \sum_{a,b} (K^T)_{ba} |a\rangle|b\rangle = \sum_{a,b} K_{ab} |a\rangle|b\rangle = S_{\text{swap}} |K\rangle\!\rangle$.
- For any $M, N \in M_2(\mathbb{C})$, define the Kraus-rank-1 CP maps $\mathcal{F}_M(\rho) := M \rho M^\dagger$ and $\mathcal{E}_N(\rho) := N \rho N^\dagger$. Since $(M K N)|a\rangle = M K (N |a\rangle)$ and $|M K N\rangle\!\rangle = (N^T \otimes M)|K\rangle\!\rangle$, the Choi matrix of $\mathcal{F}_M \circ \Lambda \circ \mathcal{E}_N$ is
  $$C_{\mathcal{F}_M \circ \Lambda \circ \mathcal{E}_N} = (N^T \otimes M)\, C_\Lambda\, (N^T \otimes M)^\dagger.$$

> **Why arXiv:2506.06089 got stuck at Kraus rank 4:** In Proposition 3 of arXiv:2506.06089, the authors sought $A, B \in M_2(\mathbb{C})$ solving $A K_i B = K_i^T$ *for each Kraus operator individually*. For Kraus rank $4$, this imposes $16$ scalar equations in $8$ complex unknowns (overdetermined), and for Kraus rank $\le 3$ its rational formula has vanishing denominators on a measure-zero set. Passing to the Choi matrix automatically incorporates the $U(r)$ unitary freedom of Kraus representations: $\Lambda^T = \mathcal{F}_M \circ \Lambda \circ \mathcal{E}_N$ only requires $M K_i N = \sum_{j=1}^r U_{ij} K_j^T$ for some $U \in U(r)$, i.e., $C_{\Lambda^T} = (N^T \otimes M) C_\Lambda (N^T \otimes M)^\dagger$.

---

### Lemma 1 (Universal Transposition-Simulation Lemma for All Non-EB Qubit Maps)

> **Lemma 1.** Let $\Lambda_1 : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ be **any** single-qubit CP map that is **not entanglement-breaking** (equivalently, its Choi matrix $C_1 := C_{\Lambda_1} \succeq 0$ is an entangled $4\times 4$ positive semidefinite matrix, of any rank $r \in \{1, 2, 3, 4\}$). Then there exist invertible matrices $M, N \in GL(2, \mathbb{C})$ such that
> $$\Lambda_1^T(\rho) = M\,\Lambda_1(N\rho N^\dagger)\,M^\dagger \qquad \forall \rho \in M_2(\mathbb{C}).$$

#### Proof of Lemma 1

By the Choi–Jamiołkowski isomorphism, it suffices to find $M, N \in GL(2, \mathbb{C})$ such that
$$(N^T \otimes M)\, C_1\, (N^T \otimes M)^\dagger = S_{\text{swap}}\, C_1\, S_{\text{swap}}.$$

**Step 1 (Master Swap-Filter Reduction — formally verified in `lean/Verify.lean` as `swap_filter_reduction`).**
Suppose we can find invertible matrices $A, B, X \in GL(2, \mathbb{C})$ such that the locally filtered matrix $\widehat{C}_1 := (B^T \otimes A)\, C_1\, (B^T \otimes A)^\dagger$ satisfies
$$(X \otimes X)\,\widehat{C}_1\,(X \otimes X)^\dagger = S_{\text{swap}}\,\widehat{C}_1\,S_{\text{swap}}. \tag{1}$$
Using $S_{\text{swap}}(B^T \otimes A) = (A \otimes B^T) S_{\text{swap}}$ (`swap_kron_comm`) and $S_{\text{swap}}^\dagger = S_{\text{swap}}$, Eq. (1) rewrites as
$$(X B^T \otimes X A)\, C_1\, (X B^T \otimes X A)^\dagger = (A \otimes B^T)\, (S_{\text{swap}} C_1 S_{\text{swap}})\, (A \otimes B^T)^\dagger.$$
Multiplying on the left by $A^{-1} \otimes (B^T)^{-1}$ and on the right by its adjoint gives
$$S_{\text{swap}} C_1 S_{\text{swap}} = \big((A^{-1} X B^T) \otimes ((B^T)^{-1} X A)\big)\, C_1\, \big((A^{-1} X B^T) \otimes ((B^T)^{-1} X A)\big)^\dagger.$$
Setting $M := (B^T)^{-1} X A \in GL(2, \mathbb{C})$ and $N := (A^{-1} X B^T)^T = B X^T (A^T)^{-1} \in GL(2, \mathbb{C})$ yields $(N^T \otimes M) C_1 (N^T \otimes M)^\dagger = S_{\text{swap}} C_1 S_{\text{swap}}$.

It therefore remains to verify that **every** entangled $4\times 4$ matrix $C_1 \succeq 0$ admits $A, B, X \in GL(2, \mathbb{C})$ satisfying (1). We exhaust all possible ranks $\operatorname{rank}(C_1) \in \{1, 2, 3, 4\}$ via four elementary, self-contained cases (which also recover the Verstraete–Dehaene–De Moor two-qubit SLOCC normal forms without external black-box theorems):

---

#### Case A: $\ker(C_1)$ contains no nonzero product vector $|u \otimes v\rangle$
*(Note: This automatically covers **all rank-4** matrices $C_1 \succ 0$ as well as **all rank-3** matrices whose 1D kernel is spanned by an entangled vector.)*

1. **Positive lower bound on product states:** The set of unit product vectors $\{|u\otimes v\rangle : u, v \in \mathbb{C}^2, \|u\| = \|v\| = 1\}$ is the continuous image of the compact space $S^3 \times S^3$. Since $C_1 \succeq 0$ and no unit product vector lies in $\ker(C_1)$, the continuous function $(u, v) \mapsto \langle u\otimes v | C_1 | u\otimes v \rangle$ is strictly positive on $S^3 \times S^3$, hence attains a strictly positive minimum
   $$\delta := \min_{\|u\|=\|v\|=1} \langle u \otimes v | C_1 | u \otimes v \rangle > 0.$$

2. **Coercivity on $SL(2, \mathbb{C}) \times SL(2, \mathbb{C})$:** Consider the smooth nonnegative function
   $$f(L_A, L_B) := \operatorname{Tr}\!\left((L_A \otimes L_B)\, C_1\, (L_A \otimes L_B)^\dagger\right) = \operatorname{Tr}\!\left((L_A^\dagger L_A \otimes L_B^\dagger L_B)\, C_1\right)$$
   for $(L_A, L_B) \in SL(2, \mathbb{C}) \times SL(2, \mathbb{C})$. Let $r := \|L_A\|_{\text{op}}$ and $s := \|L_B\|_{\text{op}}$ be the largest singular values of $L_A$ and $L_B$, with corresponding unit right singular vectors $u, v \in \mathbb{C}^2$. Because $|\det(L_A)| = \sigma_{\max}(L_A)\sigma_{\min}(L_A) = 1$, we have $r \ge 1$ and likewise $s \ge 1$. Moreover, $L_A^\dagger L_A - r^2|u\rangle\langle u| \succeq 0$ and $L_B^\dagger L_B - s^2|v\rangle\langle v| \succeq 0$. Since the tensor product of positive semidefinite operators is positive semidefinite and $C_1 \succeq 0$,
   $$L_A^\dagger L_A \otimes L_B^\dagger L_B \succeq r^2 |u\rangle\langle u| \otimes s^2 |v\rangle\langle v| = r^2 s^2 |u\otimes v\rangle\langle u\otimes v|,$$
   and hence
   $$f(L_A, L_B) \ge r^2 s^2 \langle u\otimes v | C_1 | u\otimes v \rangle \ge \delta\, r^2 s^2 \ge \delta \max(r^2, s^2).$$
   Thus the sublevel set $\{(L_A, L_B) \in SL(2,\mathbb{C})^2 : f(L_A, L_B) \le f(I_2, I_2)\}$ is closed and bounded (hence compact in $\mathbb{C}^{2\times 2} \times \mathbb{C}^{2\times 2}$). Therefore $f$ attains its global minimum at some $(L_A^*, L_B^*) \in SL(2, \mathbb{C}) \times SL(2, \mathbb{C})$.

3. **Locally maximally mixed marginals:** Put $\tilde{C}_1 := (L_A^* \otimes L_B^*) C_1 (L_A^* \otimes L_B^*)^\dagger$. For any traceless Hermitian matrix $H \in M_2(\mathbb{C})$ ($\operatorname{Tr} H = 0, H^\dagger = H$) and any $\epsilon \in \mathbb{R}$, we have $\det(e^{\epsilon H}) = e^{\epsilon \operatorname{Tr} H} = 1$, so $e^{\epsilon H} L_A^* \in SL(2, \mathbb{C})$. By first-order optimality at $\epsilon = 0$:
   $$0 = \left.\frac{d}{d\epsilon}\right|_{\epsilon=0} \operatorname{Tr}\!\left((e^{\epsilon H} \otimes I_2)\,\tilde{C}_1\,(e^{\epsilon H} \otimes I_2)\right) = 2 \operatorname{Tr}\!\left(H\,\operatorname{Tr}_B(\tilde{C}_1)\right).$$
   Since $\operatorname{Tr}_B(\tilde{C}_1)$ is Hermitian and orthogonal (in Hilbert–Schmidt inner product) to every traceless Hermitian $2\times 2$ matrix, we must have $\operatorname{Tr}_B(\tilde{C}_1) = c I_2$ with $c = \frac{1}{2}\operatorname{Tr}(\tilde{C}_1) > 0$. By the identical variation on $L_B^*$, $\operatorname{Tr}_A(\tilde{C}_1) = c I_2$.

4. **$SO(3)$-SVD and Bell-diagonalization:** Expanding $\tilde{C}_1$ in the Pauli basis $\{\sigma_0 = I_2, \sigma_1 = \sigma_x, \sigma_2 = \sigma_y, \sigma_3 = \sigma_z\}$, the marginal conditions $\operatorname{Tr}_B(\tilde{C}_1) = \operatorname{Tr}_A(\tilde{C}_1) = c I_2$ force all single-qubit Bloch vectors to vanish:
   $$\tilde{C}_1 = \frac{c}{2}\!\left(I_2 \otimes I_2 + \sum_{i,j=1}^3 T_{ij}\,\sigma_i \otimes \sigma_j\right), \qquad T_{ij} := \frac{1}{2c}\operatorname{Tr}\!\big(\tilde{C}_1(\sigma_i \otimes \sigma_j)\big) \in \mathbb{R}.$$
   Let $T = O_A \Sigma O_B^T$ be an ordinary singular value decomposition of the real $3\times 3$ matrix $T$, with $O_A, O_B \in O(3)$ and $\Sigma = \operatorname{diag}(\sigma_1, \sigma_2, \sigma_3)$ ($\sigma_k \ge 0$). To ensure **proper** rotations in $SO(3)$ regardless of the sign of $\det(T)$:
   - If $\det(O_A) = -1$, replace the third column of $O_A$ by its negative and negate the $(3,3)$ entry of $\Sigma$.
   - If $\det(O_B) = -1$, replace the third column of $O_B$ by its negative and negate the $(3,3)$ entry of $\Sigma$.
   This yields $T = R_A D R_B^T$ with $R_A, R_B \in SO(3)$ and $D = \operatorname{diag}(d_1, d_2, d_3) \in \mathbb{R}^{3\times 3}$ (where $d_1, d_2 \ge 0$ and $d_3 = \pm \sigma_3$ carries the sign of $\det(T)$).
   By the surjective group homomorphism $\pi : SU(2) \to SO(3)$ defined by $U \sigma_i U^\dagger = \sum_{k=1}^3 \pi(U)_{ki} \sigma_k$, choose $U_A, U_B \in SU(2)$ with $\pi(U_A) = R_A^T$ and $\pi(U_B) = R_B^T$. Setting $B^T := U_A L_A^* \in SL(2,\mathbb{C})$ and $A := U_B L_B^* \in SL(2,\mathbb{C})$, we obtain
   $$\widehat{C}_1 = (B^T \otimes A) C_1 (B^T \otimes A)^\dagger = \frac{c}{2}\!\left(I_2 \otimes I_2 + \sum_{k=1}^3 d_k\,\sigma_k \otimes \sigma_k\right).$$
   Since $S_{\text{swap}} (\sigma_k \otimes \sigma_k) S_{\text{swap}} = \sigma_k \otimes \sigma_k$ for every $k \in \{0, 1, 2, 3\}$, $\widehat{C}_1$ satisfies (1) with $X = I_2$ (formally verified in `lean/Verify.lean` as `caseA_bell_diagonal_swap_invariant`).

---

#### Case B: $\operatorname{rank}(C_1) = 3$ and $\ker(C_1) = \operatorname{span}\{|u \otimes v\rangle\}$ is a product line

1. **Aligning the kernel to $|01\rangle$:** Choose $L_A^{(0)}, L_B^{(0)} \in GL(2, \mathbb{C})$ such that $(L_A^{(0)\dagger})^{-1}|u\rangle = |0\rangle$ and $(L_B^{(0)\dagger})^{-1}|v\rangle = |1\rangle$. Then $C_1' := (L_A^{(0)} \otimes L_B^{(0)}) C_1 (L_A^{(0)} \otimes L_B^{(0)})^\dagger$ satisfies $\ker(C_1') = \operatorname{span}\{|01\rangle\}$. Because $C_1' \succeq 0$, the entire $|01\rangle$-row and $|01\rangle$-column of $C_1'$ vanish, and its $3\times 3$ principal submatrix $H$ on the ordered basis $\{|00\rangle, |10\rangle, |11\rangle\}$ is **strictly positive definite**:
   $$C_1' = \begin{pmatrix} h_{00} & 0 & h_{02} & h_{03} \\ 0 & 0 & 0 & 0 \\ h_{02}^* & 0 & h_{22} & h_{23} \\ h_{03}^* & 0 & h_{23}^* & h_{33} \end{pmatrix}, \qquad H = \begin{pmatrix} h_{00} & h_{02} & h_{03} \\ h_{02}^* & h_{22} & h_{23} \\ h_{03}^* & h_{23}^* & h_{33} \end{pmatrix} \succ 0.$$

2. **Triangular elimination (`caseB_triangular_elimination`):** For $x, y \in \mathbb{C}$, define the invertible triangular matrices
   $$L_A^{(1)} := \begin{pmatrix} 1 & 0 \\ x & 1 \end{pmatrix}, \qquad L_B^{(1)} := \begin{pmatrix} 1 & y \\ 0 & 1 \end{pmatrix} \in SL(2, \mathbb{C}).$$
   Since $(L_A^{(1)\dagger} \otimes L_B^{(1)\dagger})|01\rangle = |01\rangle$, conjugation by $L_A^{(1)} \otimes L_B^{(1)}$ preserves the zero $|01\rangle$-row and column. On the remaining basis $\{|00\rangle, |10\rangle, |11\rangle\}$, the $(0, 2)$ and $(3, 2)$ entries of $C_1'' := (L_A^{(1)} \otimes L_B^{(1)}) C_1' (L_A^{(1)} \otimes L_B^{(1)})^\dagger$ are
   $$(C_1'')_{02} = h_{00} x^* + h_{02} + h_{03} y^*, \qquad (C_1'')_{32} = h_{03}^* x^* + h_{23}^* + h_{33} y^*.$$
   The $2\times 2$ coefficient matrix $\begin{pmatrix} h_{00} & h_{03} \\ h_{03}^* & h_{33} \end{pmatrix}$ is a principal submatrix of $H \succ 0$, hence is strictly positive definite and invertible. Solving this $2\times 2$ system uniquely yields $(x, y) \in \mathbb{C}^2$ making $(C_1'')_{02} = (C_1'')_{20} = (C_1'')_{32} = (C_1'')_{23} = 0$ (`caseB_triangular_elimination`).

3. **Realizing the off-diagonal coupling and applying $X$ (`caseB_jordan_swap_identity`):** Because $C_1''$ is congruent to $C_1'$ via an invertible matrix preserving $\operatorname{span}\{|01\rangle\}$, its $3\times 3$ block on $\{|00\rangle, |10\rangle, |11\rangle\}$ remains strictly positive definite, so $p := (C_1'')_{00} > 0$, $q := (C_1'')_{33} > 0$, and the Schur complement $r := (C_1'')_{22} > 0$. Moreover, $(C_1'')_{03} \neq 0$: if $(C_1'')_{03} = 0$, then $C_1'' = p|00\rangle\langle 00| + r|10\rangle\langle 10| + q|11\rangle\langle 11|$ would be separable, contradicting that $C_1$ is entangled. Since $(C_1'')_{03} \neq 0$, its phase $\theta := \arg((C_1'')_{03})$ is well-defined; applying the diagonal phase unitary $U_{\text{ph}} = \operatorname{diag}(e^{-i\theta/2}, e^{i\theta/2}) \otimes I_2$ produces
   $$\widehat{C}_1 = \begin{pmatrix} p & 0 & 0 & d \\ 0 & 0 & 0 & 0 \\ 0 & 0 & r & 0 \\ d & 0 & 0 & q \end{pmatrix},$$
   with $p, q, r > 0$ and $d := |(C_1'')_{03}| > 0$.
   Let $a := p^{1/4} > 0$, $b := q^{1/4} > 0$, and define
   $$X := \begin{pmatrix} 0 & a/b \\ b/a & 0 \end{pmatrix} \in GL(2, \mathbb{C})$$
   (note $\det X = -1$, so $X$ is invertible; equivalently $i X \in SL(2, \mathbb{C})$ induces the identical congruence).
   Direct multiplication (`caseB_jordan_swap_identity`) verifies
   $$(X \otimes X)\,\widehat{C}_1\,(X \otimes X)^\dagger = \begin{pmatrix} p & 0 & 0 & d \\ 0 & r & 0 & 0 \\ 0 & 0 & 0 & 0 \\ d & 0 & 0 & q \end{pmatrix} = S_{\text{swap}}\,\widehat{C}_1\,S_{\text{swap}},$$
   establishing (1) for Case B.

---

#### Case C: $\operatorname{rank}(C_1) = 2$

Identify $\mathbb{C}^2 \otimes \mathbb{C}^2 \cong M_2(\mathbb{C})$ via $\sum_{i,j=0}^1 m_{ij}|i\rangle|j\rangle \leftrightarrow M = (m_{ij})$, under which $(L_A \otimes L_B)\cdot M = L_A M L_B^T$, $S_{\text{swap}} \cdot M = M^T$, and a nonzero vector is a product vector iff $\operatorname{rank}(M) = 1$ (i.e., $\det M = 0$).

Let $V := \operatorname{range}(C_1) \subset M_2(\mathbb{C})$ ($\dim V = 2$) with basis $\{M_1, M_2\}$, and consider the homogeneous quadratic polynomial $P(\alpha, \beta) := \det(\alpha M_1 + \beta M_2)$.

- **Why $P(\alpha, \beta)$ cannot vanish identically:** Suppose $\det(\alpha M_1 + \beta M_2) = 0$ for all $\alpha, \beta \in \mathbb{C}$. Then every nonzero $M \in V$ has rank $1$. Write $M_1 = |u_1\rangle\langle v_1|$ and $M_2 = |u_2\rangle\langle v_2|$ with nonzero $u_k, v_k \in \mathbb{C}^2$. If both $\{u_1, u_2\}$ and $\{v_1, v_2\}$ were linearly independent, then $M_1 + M_2$ would have rank $2$, contradicting $\det(M_1 + M_2) = 0$. Hence either $u_1 \parallel u_2$ (so every element of $V$ is a product vector $|u_1\rangle \otimes |w\rangle$) or $v_1 \parallel v_2$ (so every element of $V$ is a product vector $|w\rangle \otimes |v_1^*\rangle$). In either case, every eigenvector in the spectral decomposition $C_1 = \lambda_1 |w_1\rangle\langle w_1| + \lambda_2 |w_2\rangle\langle w_2|$ is a product vector, making $C_1$ separable — a contradiction.

By the Fundamental Theorem of Algebra, the nonzero homogeneous quadratic $P(\alpha, \beta)$ has either two distinct roots or one double root in $\mathbb{C}P^1$:

- **Subcase C1 (Two distinct roots):** $V$ contains two linearly independent rank-1 matrices $M_1 = |a_1\rangle\langle b_1^*|$ and $M_2 = |a_2\rangle\langle b_2^*|$. Neither $a_1 \parallel a_2$ nor $b_1 \parallel b_2$ (otherwise every combination in $V$ would have rank $\le 1$, giving $P \equiv 0$). Choosing $B^T, A \in GL(2, \mathbb{C})$ sending $a_1 \mapsto |0\rangle, a_2 \mapsto |1\rangle$ and $b_1 \mapsto |0\rangle, b_2 \mapsto |1\rangle$ maps $V$ onto $\operatorname{span}\{|00\rangle, |11\rangle\}$. Every vector in $\operatorname{span}\{|00\rangle, |11\rangle\}$ is fixed by $S_{\text{swap}}$, so $\widehat{C}_1$ satisfies (1) with $X = I_2$ (`caseC_two_roots_swap_invariant`).
- **Subcase C2 (One double root):** Let $M_1$ span the unique rank-1 line in $V$. Choose $L_A^{(0)}, L_B^{(0)} \in GL(2, \mathbb{C})$ so that $L_A^{(0)} M_1 (L_B^{(0)})^T = E_{00} := \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$, and let $M_2' = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ be the image of $M_2$. Then $\det(\alpha E_{00} + \beta M_2') = \alpha\beta d + \beta^2(ad - bc)$ has a double root at $\beta = 0$ iff $d = 0$ and $bc \neq 0$. Replacing $M_2'$ by $M_2'' = M_2' - a E_{00} = \begin{pmatrix} 0 & b \\ c & 0 \end{pmatrix}$ and applying $L_A^{(1)} = \operatorname{diag}(1, b/c)$, $L_B^{(1)} = I_2$ fixes $E_{00}$ and sends $M_2'' \mapsto b\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. Thus the filtered range is $\operatorname{span}\{|00\rangle, |01\rangle + |10\rangle\}$. Every vector in this subspace is fixed by $S_{\text{swap}}$, so $\widehat{C}_1$ satisfies (1) with $X = I_2$ (`caseC_double_root_swap_invariant`).

---

#### Case D: $\operatorname{rank}(C_1) = 1$

Here $C_1 = |\psi\rangle\langle\psi|$ for an entangled vector $|\psi\rangle \in \mathbb{C}^2 \otimes \mathbb{C}^2$, so its $2\times 2$ coefficient matrix $M_\psi$ is invertible ($\det M_\psi \neq 0$). Choosing $B^T = M_\psi^{-1}, A = I_2$ maps $|\psi\rangle \mapsto |00\rangle + |11\rangle$, which is fixed by $S_{\text{swap}}$, so $\widehat{C}_1$ satisfies (1) with $X = I_2$ (`caseD_rank1_swap_invariant`).

This exhausts all ranks $\{1, 2, 3, 4\}$ and completes the proof of **Lemma 1**. $\blacksquare$

---

### Proof of Theorem 1 (Conclusion with Arbitrary Intermediate CP Filter $\widetilde{\Lambda}$)

Assume that $\Lambda_2 \circ \widetilde{\Lambda} \circ \Lambda_1$ is not EB.

1. **$\Lambda_1$ is not EB:** If $\Lambda_1$ were EB, it would have a measure-and-prepare form $\Lambda_1(\rho) = \sum_k \operatorname{Tr}(E_k \rho) \sigma_k$ ($E_k \succeq 0, \sigma_k \succeq 0$). Then $(\Lambda_2 \circ \widetilde{\Lambda} \circ \Lambda_1)(\rho) = \sum_k \operatorname{Tr}(E_k \rho)\,(\Lambda_2 \circ \widetilde{\Lambda})(\sigma_k)$ would also have separable Choi matrix, hence would be EB — contradiction.
2. **Apply Lemma 1:** There exist invertible $M, N \in GL(2, \mathbb{C})$ such that $\Lambda_1^T = \mathcal{F}_M \circ \Lambda_1 \circ \mathcal{E}_N$.
3. **Transfer to the midpoint channel:** Because $\Lambda_2 \circ \widetilde{\Lambda} \circ \Lambda_1$ is not EB, its Choi operator
   $$\Omega := (\mathrm{id} \otimes \Lambda_2 \circ \widetilde{\Lambda} \circ \Lambda_1)(|\phi^+\rangle\langle\phi^+|)$$
   is entangled (and in particular $\Omega \neq 0$). Using $(\mathrm{id}\otimes\Lambda_1)(|\phi^+\rangle\langle\phi^+|) = (\Lambda_1^T\otimes\mathrm{id})(|\phi^+\rangle\langle\phi^+|)$ and Lemma 1:
   $$\begin{aligned}
   \Omega
   &= \big(\Lambda_1^T \otimes (\Lambda_2 \circ \widetilde{\Lambda})\big)(|\phi^+\rangle\langle\phi^+|) \\
   &= \big((\mathcal{F}_M \circ \Lambda_1 \circ \mathcal{E}_N) \otimes (\Lambda_2 \circ \widetilde{\Lambda})\big)(|\phi^+\rangle\langle\phi^+|) \\
   &= (\mathcal{F}_M \otimes \mathrm{id}) \circ (\Lambda_1 \otimes \Lambda_2)\!\Big((\mathcal{E}_N \otimes \widetilde{\Lambda})(|\phi^+\rangle\langle\phi^+|)\Big).
   \end{aligned}$$
4. **Positivity of $c$ and validity of $\rho$:** Set $\sigma := (\mathcal{E}_N \otimes \widetilde{\Lambda})(|\phi^+\rangle\langle\phi^+|)$ and $c := \operatorname{Tr}(\sigma)$. Since both $\mathcal{E}_N$ and $\widetilde{\Lambda}$ are CP maps, $\sigma \succeq 0$, so $c \ge 0$. If $c = 0$, then $\sigma \succeq 0$ with $\operatorname{Tr}(\sigma) = 0$ would imply $\sigma = 0$, hence $\Omega = 0$, contradicting that $\Omega$ is entangled. Thus $c > 0$, and $\rho := \sigma / c$ is a valid two-qubit density matrix satisfying
   $$\Omega = c \cdot (\mathcal{F}_M \otimes \mathrm{id})\!\big((\Lambda_1 \otimes \Lambda_2)(\rho)\big).$$
5. **Separability preservation of $\mathcal{F}_M \otimes \mathrm{id}$:** If $(\Lambda_1 \otimes \Lambda_2)(\rho)$ were separable, i.e., $(\Lambda_1 \otimes \Lambda_2)(\rho) = \sum_i p_i \alpha_i \otimes \beta_i$ with $p_i > 0$ and $\alpha_i, \beta_i \succeq 0$, then
   $$\Omega = \sum_i c\, p_i\, (M \alpha_i M^\dagger) \otimes \beta_i$$
   would be a nonnegative sum of positive semidefinite product operators, i.e., separable — contradicting that $\Omega$ is entangled. Therefore $(\Lambda_1 \otimes \Lambda_2)(\rho)$ is entangled, so $\Lambda_1 \otimes \Lambda_2$ is **not entanglement-annihilating**. $\blacksquare$

---

## Part II: Complete Disproof of the Quantitative Negativity Midpoint Inequality (Theorem 2)

While Theorem 1 shows that the midpoint configuration is *qualitatively* optimal (never EA unless the endpoint configuration is EB), **the quantitative negativity inequality**
$$\max_{\rho} \mathcal{N}\!\left((\Lambda_1 \otimes \Lambda_2)(\rho)\right) \;\stackrel{?}{\ge}\; \max_{\rho} \mathcal{N}\!\left((\mathrm{id} \otimes \Lambda_2 \circ \Lambda_1)(\rho)\right)$$
**is FALSE**, even when $\Lambda_1 = \Lambda_2 = \Lambda$ is a single identical physical qubit channel.

### 1. The Standard $T_1/T_2$ Decoherence Family $\Lambda_{\gamma, \eta}$

For $0 < \gamma < 1$ and $0 < \eta \le \sqrt{1 - \gamma}$, consider the amplitude-damping + dephasing ($T_1/T_2$) channel (which has **Kraus rank 3** for $0 < \eta < \sqrt{1 - \gamma}$, and reduces to **Kraus rank 2** pure amplitude damping on the boundary $\eta = \sqrt{1 - \gamma}$ where $K_2 = 0$):
$$\Lambda_{\gamma,\eta}\!\begin{pmatrix} a & b \\ b^* & d \end{pmatrix} = \begin{pmatrix} a + \gamma d & \eta b \\ \eta b^* & (1-\gamma) d \end{pmatrix},$$
with Kraus operators
$$K_0 = \begin{pmatrix} 1 & 0 \\ 0 & \eta \end{pmatrix}, \qquad K_1 = \begin{pmatrix} 0 & \sqrt{\gamma} \\ 0 & 0 \end{pmatrix}, \qquad K_2 = \begin{pmatrix} 0 & 0 \\ 0 & \sqrt{1 - \gamma - \eta^2} \end{pmatrix}, \qquad \sum_{k=0}^2 K_k^\dagger K_k = I_2.$$
Its composition is $\Lambda_{\gamma,\eta}^2 = \Lambda_{g_2, \eta^2}$ where $g_2 := 1 - (1-\gamma)^2 = 2\gamma - \gamma^2$.

We first compute exact closed-form optima **within the aligned input family** $|\psi_u\rangle = \sqrt{1-u}|00\rangle + \sqrt{u}|11\rangle$ ($u \in (0, 1)$):

- **Aligned endpoint negativity on $|\psi_u\rangle$:**
  $$\big((\mathrm{id} \otimes \Lambda_{\gamma,\eta}^2)(|\psi_u\rangle\langle\psi_u|)\big)^{T_B} = \begin{pmatrix} 1-u & 0 & 0 & 0 \\ 0 & 0 & \eta^2\sqrt{u(1-u)} & 0 \\ 0 & \eta^2\sqrt{u(1-u)} & g_2 u & 0 \\ 0 & 0 & 0 & (1-g_2)u \end{pmatrix}.$$
  The unique negative eigenvalue comes from the central $2\times 2$ block:
  $$\lambda_{\min}^{\text{end}}(u) = \frac{g_2 u - \sqrt{g_2^2 u^2 + 4\eta^4 u(1-u)}}{2}.$$
  Differentiating with respect to $u$ gives the unique minimizer $u^* = \frac{\eta^2}{g_2 + 2\eta^2} \in (0, \frac{1}{2})$, at which the discriminant simplifies to a perfect square $\sqrt{(g_2^2 - 4\eta^4)(u^*)^2 + 4\eta^4 u^*} = \eta^2$, yielding the exact aligned optimum (and lower bound on the unrestricted endpoint maximum):
  $$\max_\rho \mathcal{N}\!\left((\mathrm{id}\otimes\Lambda_{\gamma,\eta}^2)(\rho)\right) \;\ge\; \mathcal{N}_{\text{end}}^{\text{aligned}}(\Lambda_{\gamma,\eta}) := -\lambda_{\min}^{\text{end}}(u^*) = \frac{\eta^4}{2\gamma - \gamma^2 + 2\eta^2}.$$
- **Aligned midpoint negativity on $|\psi_u\rangle$:**
  The central $2\times 2$ block of $\big((\Lambda_{\gamma,\eta}\otimes\Lambda_{\gamma,\eta})(|\psi_u\rangle\langle\psi_u|)\big)^{T_B}$ is $\begin{pmatrix} \gamma(1-\gamma)u & \eta^2\sqrt{u(1-u)} \\ \eta^2\sqrt{u(1-u)} & \gamma(1-\gamma)u \end{pmatrix}$, whose optimum over $u \in [0, 1]$ is
  $$\mathcal{N}_{\text{mid}}^{\text{aligned}}(\Lambda_{\gamma,\eta}) := \max_{u \in [0,1]} \mathcal{N}\!\left((\Lambda_{\gamma,\eta}\otimes\Lambda_{\gamma,\eta})(|\psi_u\rangle\langle\psi_u|)\right) = \frac{\sqrt{\gamma^2(1-\gamma)^2 + \eta^4} - \gamma(1-\gamma)}{2} = \frac{\eta^4}{2\big(\gamma(1-\gamma) + \sqrt{\gamma^2(1-\gamma)^2 + \eta^4}\big)}.$$
  For every $\gamma \in (0, \frac{2}{3})$, taking $\eta \to 0^+$ yields the exact asymptotic ratio **within the aligned family**:
  $$\lim_{\eta \to 0^+} \frac{\mathcal{N}_{\text{end}}^{\text{aligned}}(\Lambda_{\gamma,\eta})}{\mathcal{N}_{\text{mid}}^{\text{aligned}}(\Lambda_{\gamma,\eta})} = \frac{4\gamma(1-\gamma)}{2\gamma - \gamma^2} = \frac{4(1-\gamma)}{2-\gamma} \in (1, 2),$$
  approaching a factor of **$2$** as $\gamma \to 0^+$. Note that while $\mathcal{N}_{\text{end}}^{\text{aligned}}$ and $\mathcal{N}_{\text{mid}}^{\text{aligned}}$ are each lower bounds on their respective unrestricted optima (so their quotient alone does not prove an unrestricted asymptotic bound for all $(\gamma,\eta)$), numerical floating-point primal-dual ADMM SDP evidence in `scripts/verify_all.py` corroborates at each tested parameter point that the unrestricted midpoint maximum matches $\mathcal{N}_{\text{mid}}^{\text{aligned}}$ (e.g., $\mathcal{N}_{\text{end}}^{\text{aligned}} / \text{SDP\_UB}_{\text{num}} = 1.9273\times$ at $(\gamma, \eta) = (0.05, 0.02)$). For the flagship witness $(\gamma,\eta) = (\frac{1}{4}, \frac{1}{2})$ below, we provide a **fully rigorous, machine-verified** unrestricted midpoint upper bound with zero floating-point error.

### 2. Exact Rational Flagship Witness $(\gamma, \eta) = (\frac{1}{4}, \frac{1}{2})$ and Machine-Verified Dual Certificate

Set $\gamma = \frac{1}{4}$ and $\eta = \frac{1}{2}$ (note that $\Lambda_{1/4, 1/2} = \frac{1}{3}(\mathcal{Z} \circ \Lambda^{\text{AD}}_{3/4}) + \frac{2}{3}\mathrm{id}$ has Kraus rank 3). Then $g_2 = \frac{7}{16}$, $\eta^2 = \frac{1}{4}$, and:

1. **Endpoint lower bound (`endpoint_exact_witness` in `lean/Verify.lean`):**
   Take $|\hat{\psi}_{\text{end}}\rangle = \sqrt{\frac{11}{15}}|00\rangle + \sqrt{\frac{4}{15}}|11\rangle$ and $|\hat{\varphi}_{\text{end}}\rangle = \sqrt{\frac{11}{15}}|01\rangle - \sqrt{\frac{4}{15}}|10\rangle$. Direct calculation yields
   $$\langle\hat{\varphi}_{\text{end}}|\big((\mathrm{id} \otimes \Lambda_{1/4,1/2}^2)(|\hat{\psi}_{\text{end}}\rangle\langle\hat{\psi}_{\text{end}}|)\big)^{T_B}|\hat{\varphi}_{\text{end}}\rangle = -\frac{1}{15},$$
   with direct diagonalization confirming that the negativity on $|\hat{\psi}_{\text{end}}\rangle$ equals $\frac{1}{15}$ exactly. This rigorously proves $\max_\rho \mathcal{N}((\mathrm{id} \otimes \Lambda_{1/4,1/2}^2)(\rho)) \ge \frac{1}{15}$.

2. **Certified unrestricted global midpoint upper bound (`dual_sdp_matrix_identity`, `midpoint_exact_sos_identity`, `midpoint_universal_lower_bound` in `lean/Verify.lean`):**
   By Proposition 5 of arXiv:2506.06089, for any pure two-qubit vectors $\psi, \varphi \in \mathbb{C}^4$,
   $$\langle\varphi|\big((\Lambda_{1/4,1/2}\otimes\Lambda_{1/4,1/2})(|\psi\rangle\langle\psi|)\big)^{T_B}|\varphi\rangle = \operatorname{Tr}\!\left((|\psi^*\rangle\langle\psi^*|\otimes|\varphi\rangle\langle\varphi|)\,C^{T_{B'}}\right),$$
   where $C = C_{\Lambda_{1/4,1/2}}^{AA'} \otimes C_{\Lambda_{1/4,1/2}}^{BB'}$ is the $16\times 16$ Choi matrix on $ABA'B'$.
   We exhibit an **exact pure-integer dual SDP decomposition**
   $$32\,C^{T_{B'}} + 2\,I_{16} = Q_{32} + R_{32}^{T_{A'B'}},$$
   where $Q_{32} \succeq 0$ and $R_{32} \succeq 0$ are explicit positive-integer sums of $12$ and $9$ rank-1 outer products respectively. Writing $w = \psi^* \otimes \varphi \in \mathbb{C}^{16}$ and $w' = \psi^* \otimes \varphi^* \in \mathbb{C}^{16}$, this gives the exact **21-term complex sum-of-squares identity** valid for **all** $\psi, \varphi \in \mathbb{C}^4$:
   $$\begin{aligned}
   &32\,\operatorname{Re}\langle\varphi|\big((\Lambda_{1/4,1/2}\otimes\Lambda_{1/4,1/2})(|\psi\rangle\langle\psi|)\big)^{T_B}|\varphi\rangle + 2\,\|\psi\|^2\|\varphi\|^2 \\
   &\quad = 14|w_0 + w_{10}|^2 + 4|w_0|^2 + |w_1 + 2w_4 + w_{11} + 2w_{14}|^2 + |w_1 + 2w_{14}|^2 + |2w_4 + w_{11}|^2 \\
   &\qquad + 2|w_4|^2 + |w_3 - w_6|^2 + |w_6|^2 + 10|w_5 + w_{15}|^2 + 2|w_5|^2 + |w_9|^2 + 4|w_{12}|^2 \\
   &\qquad + 14|w'_0 + w'_5|^2 + 2|w'_0|^2 + |w'_2 + w'_7 + 2w'_8 + 2w'_{13}|^2 + |w'_2 + 2w'_{13}|^2 + |w'_7 + 2w'_8|^2 \\
   &\qquad + 2|w'_8|^2 + |w'_3 - w'_9|^2 + 10|w'_{10} + w'_{15}|^2 + 2|w'_{10}|^2 \;\ge\; 0.
   \end{aligned}$$
   Consequently, for every unit pure state $|\psi\rangle \in \mathbb{C}^4$ and every unit vector $|\varphi\rangle \in \mathbb{C}^4$,
   $$\langle\varphi|\big((\Lambda_{1/4,1/2}\otimes\Lambda_{1/4,1/2})(|\psi\rangle\langle\psi|)\big)^{T_B}|\varphi\rangle \ge -\frac{1}{16},$$
   so $\big((\Lambda_{1/4,1/2}\otimes\Lambda_{1/4,1/2})(\rho)\big)^{T_B} + \frac{1}{16}I_4 \succeq 0$ for every pure state and hence by linearity for every mixed state $\rho$. Moreover, the partial transpose $\sigma^{T_B}$ of any two-qubit state $\sigma$ has **at most one negative eigenvalue** (Sanpera–Tarrach–Vidal 1998; self-contained proof: for any product vector $|u\otimes v\rangle$, $\langle u\otimes v|\sigma^{T_B}|u\otimes v\rangle = \langle u\otimes v^*|\sigma|u\otimes v^*\rangle \ge 0$, and by the homogeneous determinant argument of Case C every 2-dimensional subspace of $\mathbb{C}^2\otimes\mathbb{C}^2$ contains a nonzero product vector, so $\sigma^{T_B}$ cannot be strictly negative definite on any 2-dimensional subspace). Hence $\mathcal{N}(\sigma) = \max(0, -\lambda_{\min}(\sigma^{T_B}))$, giving the **unrestricted** bound
   $$\max_{\rho} \mathcal{N}\!\left((\Lambda_{1/4,1/2} \otimes \Lambda_{1/4,1/2})(\rho)\right) \le \frac{1}{16} < \frac{1}{15} \le \max_{\rho} \mathcal{N}\!\left((\mathrm{id} \otimes \Lambda_{1/4,1/2}^2)(\rho)\right),$$
   with rigorously certified separation $\max_\rho \mathcal{N}_{\text{end}} - \max_\rho \mathcal{N}_{\text{mid}} \ge \frac{1}{15} - \frac{1}{16} = \frac{1}{240}$ (attained at equality on the midpoint side by $|\psi_{\text{mid}}\rangle = \sqrt{\frac{4}{5}}|00\rangle + \sqrt{\frac{1}{5}}|11\rangle$). $\blacksquare$

### 3. Secondary Numerical Evidence (Different Channels from Section III.1 of arXiv:2506.06089)

For the channel pair studied in Section III.1 of arXiv:2506.06089 — $\Lambda_1 = \Lambda^{\text{Depol}}_p$ and $\Lambda_2 = \Lambda^{\text{AD}}_\gamma$ — numerical primal-dual ADMM SDP evidence (floating-point NumPy, without interval-arithmetic certification) together with an aligned-state grid search over $|\psi_c\rangle = \sqrt{c}|00\rangle + \sqrt{1-c}|11\rangle$ indicates that the endpoint strategy $\mathrm{id} \otimes (\Lambda^{\text{AD}}_\gamma \circ \Lambda^{\text{Depol}}_p)$ also outperforms the midpoint strategy $\Lambda^{\text{Depol}}_p \otimes \Lambda^{\text{AD}}_\gamma$ in maximal negativity:
- $(p, \gamma) = (0.20, 0.90)$: $\mathcal{N}_{\text{end}}^{\text{aligned}} = 0.03850026 > 0.03582906 \approx \text{SDP\_UB}_{\text{num}}$ (ratio $1.0746\times$).
- $(p, \gamma) = (0.25, 0.98)$: $\mathcal{N}_{\text{end}}^{\text{aligned}} = 0.00734568 > 0.00608856 \approx \text{SDP\_UB}_{\text{num}}$ (ratio $1.2065\times$).

---

## Part III: Verification Boundary (Lean 4 vs. Analytical vs. Numerical)

| Claim | Verification Status | Exact Reference |
|---|---|---|
| Master Swap-Filter Reduction (`swap_filter_reduction`), `S_swap^2 = I_4`, `S_swap(A⊗B) = (B⊗A)S_swap` (3 identities) | **Formally verified in Lean 4** (abstract `CommRing R`, zero `sorry`) | `lean/Verify.lean` §2 |
| Normal-form SWAP identities for Cases A, B (triangular elimination + Jordan SWAP), C (two roots & double root), D (6 identities) | **Formally verified in Lean 4** (abstract `CommRing R`, zero `sorry`) | `lean/Verify.lean` §3 |
| Analytic steps of Lemma 1 & Theorem 1 (compactness/coercivity on $SL(2,\mathbb{C})^2$, $SO(3)$-SVD lift to $SU(2)$, positive-definiteness of $H_{\{0,3\}}$, Case C $P\equiv 0 \Rightarrow$ separable & normal forms, Case D, $c > 0$, separability preservation of $\mathcal{F}_M \otimes \mathrm{id}$) | **Self-contained analytical proof** | `PROOF.md` Part I |
| Numerical spot-checks of Lemma 1 (Cases A and B only) | **Numerical validation** on 100 random rank-4 non-unital CPTP channels (`err ≤ 1.33e-12`, Case A) and 20 synthetic rank-3 product-kernel PSD Choi matrices (`err ≤ 1.62e-14`, Case B) | `scripts/verify_all.py` |
| Exact $16\times 16$ integer dual-SDP identity $32 C^{T_{B'}} + 2 I_{16} = Q_{32} + R_{32}^{T_{A'B'}}$ and positivity of weights | **Formally verified in Lean 4** (kernel reduction `decide`, zero `native_decide`) | `lean/Verify.lean` `dual_sdp_matrix_identity`, `dual_sdp_weights_pos` |
| Exact 21-term complex SOS identity, universal Rayleigh lower bound $\forall \psi,\varphi \in \mathbb{C}^4$, endpoint witness $\ge \frac{1}{15}$, and cross-multiplied strict gap $\ge \frac{1}{240}$ at $(\gamma,\eta)=(\frac{1}{4},\frac{1}{2})$ | **Formally verified in Lean 4** (all linearly ordered `CommRing R`, zero `sorry`) | `lean/Verify.lean` `midpoint_exact_sos_identity`, `midpoint_universal_lower_bound`, `endpoint_exact_witness`, `strict_quantitative_disproof` |
| Bridge from Rayleigh lower bound to unrestricted physical negativity ($\max_\rho \mathcal{N}_{\text{mid}} \le \frac{1}{16} < \frac{1}{15} \le \max_\rho \mathcal{N}_{\text{end}}$) via linearity + two-qubit single-negative-eigenvalue property | **Self-contained analytical proof** | `PROOF.md` Part II §2 |
| Aligned-family asymptotic $2\times$ ratio for $\Lambda_{\gamma,\eta}$ and Depol–AD parameter points | **Analytical aligned-family closed forms + numerical floating-point primal-dual ADMM SDP evidence** (no interval-arithmetic certification) | `PROOF.md` Part II §§1, 3; `scripts/verify_all.py` |
