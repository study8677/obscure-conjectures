# Elementary $\Omega(n^3)$ Disproof of the Distance Laplacian and Distance Signless Laplacian Brouwer-Type Conjectures

## 1. Background and Exact Literature Statements

For a finite, simple, undirected, connected graph $G = (V, E)$ of order $n$, let $D(G) = (d_G(u,v))_{u,v \in V}$ be its shortest-path distance matrix, let $\operatorname{Tr}_G(v) = \sum_{u \in V} d_G(u,v)$ be the transmission of vertex $v$, and let
$$W(G) = \sum_{\{u,v\} \subseteq V} d_G(u,v) = \frac{1}{2} \sum_{v \in V} \operatorname{Tr}_G(v)$$
be the Wiener index. Following Aouchiche and Hansen (2013), the **distance Laplacian** and **distance signless Laplacian** matrices are defined by
$$D^L(G) = \operatorname{diag}(\operatorname{Tr}_G(v)) - D(G), \qquad D^Q(G) = \operatorname{diag}(\operatorname{Tr}_G(v)) + D(G).$$
Let $\partial_1^L(G) \ge \partial_2^L(G) \ge \cdots \ge \partial_n^L(G) = 0$ and $\partial_1^Q(G) \ge \partial_2^Q(G) \ge \cdots \ge \partial_n^Q(G) \ge 0$ denote their eigenvalues in non-increasing order, and set
$$U_r^L(G) = \sum_{i=1}^r \partial_i^L(G), \qquad U_r^Q(G) = \sum_{i=1}^r \partial_i^Q(G) \qquad (1 \le r \le n).$$

Motivated by Brouwer's conjecture for the ordinary graph Laplacian ($\sum_{i=1}^r \lambda_i(L(G)) \le m + \binom{r+1}{2}$), two distance-spectral analogs have been studied:

1. **Distance Signless Laplacian Brouwer-Type Conjecture** (Alhevaz, Baghipur, Ganie, and Pirzada, *Linear Multilinear Algebra* 69(13), 2021, 2423–2440, Problem 1):
   > *If $G$ is a connected graph of order $n$ **that is not a path**, then for every $r \in \{2, \dots, n\}$,*
   > $$U_r^Q(G) \le W(G) + \binom{r+2}{3}. \tag{Q}$$

2. **Distance Laplacian Brouwer-Type Conjecture / Problem** (Zhou, Wang, and Chai, *Comput. Appl. Math.* 44, 2025, Paper 138; Mushtaq, Pirzada, and Khan, *Rev. Un. Mat. Argentina* 69(1), 2026, 193–202; Silin Huang, `arXiv:2606.06945`, June 2026 / *AIMS Math.* 11(10), Oct. 2026, 33617–33633):
   > *For a connected graph $G$ of order $n$ and $1 \le r \le n$ (or $2 \le r \le n$),*
   > $$U_r^L(G) \le W(G) + \binom{r+2}{3}. \tag{L}$$
   - **Scope note:** In Mushtaq et al. (2026, Section 1, p. 194), Zhou et al.'s problem is quoted as *"Determine which connected graphs of order $n$, and any $r = 2, \dots, n$, satisfy (L)"*, whereas both the Abstract of Mushtaq et al. (2026) and the Abstract/Introduction of Huang (`arXiv:2606.06945` v1, 2026) state (L) as a conjecture for any connected graph. Huang (`arXiv:2606.06945` v1, Theorem 4.8, with orders 6 and 7 handled in Theorem 4.7) proved that (L) holds for all diameter-2 graphs **except $K_{1,3}$ ($r=2$) and $K_{1,4}$ ($r=3$)**, for all graphs of diameter $\le D$ once $n \ge \lceil \frac{4}{9}(D+1)^3 \rceil$, and for all graphs with $\Delta(G) = n-k$ once $n \ge N(k)$. Diameter $\ge 3$ is a property of our new infinite counterexample families rather than a hypothesis of the original all-connected formulation.

---

## 2. Main Formally Proved Results (Machine-Checked in Pure Lean 4)

All graph-distance and algebraic results in this section are proved from scratch in [`lean/Disproof.lean`](lean/Disproof.lean) with **zero external dependencies**, **zero `sorry`**, **zero `native_decide`**, and **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with the spectral theorems formulated conditional on the explicit `EigenDecomp` premise documented below. Every shortest-path distance function $d_G$ is formally verified against graph adjacency via explicit walks and 1-Lipschitz lower bounds (`IsDist`).

**Formalization boundary:** All spectral inequalities and final disproof theorems in `lean/Disproof.lean` are proved over an abstract nontrivial linearly ordered commutative ring `OrdCommRing K` **conditional on a supplied ordered orthogonal eigendecomposition** (`EigenDecomp K n M V lam`). For real symmetric matrices $D^L(G)$ and $D^Q(G)$ over $\mathbb{R}$, the existence of such an ordered orthogonal eigendecomposition is discharged mathematically by the classical real spectral theorem, which is not re-proved inside this standalone Mathlib-free Lean file. Likewise, the final Lean declarations prove the strict spectral violations (via exact polynomial lower bounds); `broom_has_deg3` and `lollipop_has_triangle` are proved explicitly in Lean, while the tree/unicyclic/diameter classifications follow immediately from the explicit graph definitions.

### Counterexample Graph Families (0-indexed vertices $\{0, 1, \dots, n-1\}$)

1. **Path $P_n$ ($n \ge 4$, diameter $n-1 \ge 3$):** edges $(i, i+1)$ for $0 \le i \le n-2$. Wiener index $W(P_n) = \binom{n+1}{3}$.
2. **Broom tree $B_{n-2,2}$ ($n \ge 5$, non-path tree, diameter $n-2 \ge 3$):** path $0 - 1 - \dots - (n-2)$ plus leaf $(n-3) - (n-1)$. Vertex $n-3$ has degree $3$ (neighbors $n-4, n-2, n-1$; proved in `broom_has_deg3`), so $B_{n-2,2}$ is **not a path**. Wiener index $W(B_{n-2,2}) = \binom{n+1}{3} - (n - 3)$.
3. **Lollipop $L_{n-3,3}$ ($n \ge 5$, non-tree unicyclic graph, diameter $n-2 \ge 3$):** path $0 - 1 - \dots - (n-1)$ plus chord $(n-3) - (n-1)$. Vertices $\{n-3, n-2, n-1\}$ form a triangle $K_3$ (proved in `lollipop_has_triangle`), so $L_{n-3,3}$ is **neither a tree nor a path**. Wiener index $W(L_{n-3,3}) = \binom{n+1}{3} - (n - 2)$.

---

### Theorem A (Rayleigh Quotient Disproof of (L) for All $n \ge 4$)

**Lemma (Elementary Rayleigh Upper Bound on $\partial_{n-1}^L(G)$).**
For any connected graph $G$ on $n \ge 2$ vertices, the zero row sums $D^L(G)\mathbf{1} = 0$ imply that $0$ is an eigenvalue with constant eigenvector $\mathbf{1}$, and positive semidefiniteness
$$2 x^T D^L(G) x = \sum_{u,v} d_G(u,v)(x_u - x_v)^2 \ge 0$$
(with equality if and only if $x \propto \mathbf{1}$, since $d_G(u,v) > 0$ for $u \ne v$) forces $\partial_n^L(G) = 0$ to be the unique smallest eigenvalue (simple zero mode). Hence for any nonzero $x \perp \mathbf{1}$,
$$\partial_{n-1}^L(G) \le \frac{x^T D^L(G) x}{x^T x}.$$
Taking $x = e_a - e_b$ for any two distinct vertices $a, b \in V(G)$ gives $x \perp \mathbf{1}$, $x^T x = 2$, and
$$x^T D^L(G) x = \operatorname{Tr}_G(a) + \operatorname{Tr}_G(b) + 2 d_G(a,b).$$
Since $\operatorname{tr}(D^L(G)) = 2 W(G)$ and $\partial_n^L(G) = 0$, we have $U_{n-2}^L(G) = 2 W(G) - \partial_{n-1}^L(G)$, and therefore
$$U_{n-2}^L(G) - \left(W(G) + \binom{n}{3}\right) \ge W(G) - \binom{n}{3} - \frac{\operatorname{Tr}_G(a) + \operatorname{Tr}_G(b) + 2 d_G(a,b)}{2}.$$

Choosing the middle edge $a = \lfloor n/2 \rfloor - 1$, $b = \lfloor n/2 \rfloor$ yields strict violations at $r = n - 2$ for every order:

| Family | Valid Orders | Exact Lower Bound on $U_{n-2}^L(G) - \left(W(G) + \binom{n}{3}\right)$ | Lean Theorem |
| :--- | :--- | :--- | :--- |
| Path $P_n$ | **All $n \ge 4$** | $k^2 - k - 1 \ge 1$ ($n=2k$); $k^2 - \frac{3}{2} \ge \frac{5}{2}$ ($n=2k+1$) | `path_dl_brouwer_disproof` |
| Broom $B_{n-2,2}$ (non-path tree) | **All $n \ge 5$** | $k^2 - 3k + 3 \ge 3$ ($n=2k \ge 6$); $k^2 - 2k + \frac{3}{2} \ge \frac{3}{2}$ ($n=2k+1 \ge 5$) | `broom_dl_brouwer_disproof` |
| Lollipop $L_{n-3,3}$ (non-tree unicyclic) | **All $n \ge 5$** | $k^2 - 3k + 2 \ge 2$ ($n=2k \ge 6$); $k^2 - 2k + \frac{1}{2} \ge \frac{1}{2}$ ($n=2k+1 \ge 5$) | `lollipop_dl_brouwer_disproof` |

---

### Theorem B (Simultaneous $\Omega(n^3)$ Schur–Horn Disproof of BOTH (L) and (Q))

**Lemma (Schur Diagonal Majorization, `schur_majorization`).**
Let $M = V \operatorname{diag}(\lambda) V^T$ be any real symmetric $n \times n$ matrix with orthogonal $V$ and $\lambda_1 \ge \cdots \ge \lambda_n$. For any subset $S \subseteq V(G)$ of cardinality $r \in \{1, \dots, n\}$, letting $w_j = \sum_{i \in S} V_{ij}^2$ (so $0 \le w_j \le 1$ and $\sum_j w_j = r$), the exact algebraic identity
$$\sum_{j=1}^r \lambda_j - \sum_{i \in S} M_{ii} = \sum_{j=1}^r (\lambda_j - \lambda_r)(1 - w_j) + \sum_{j=r+1}^n (\lambda_r - \lambda_j) w_j \ge 0$$
implies $\sum_{i \in S} M_{ii} \le \sum_{j=1}^r \lambda_j$.

**Crucial observation:** Both $D^L(G)$ and $D^Q(G)$ have the **exact same diagonal** $\operatorname{diag}(\operatorname{Tr}_G(v))$.

Let $n = 3m$, $r = 2m$, and choose the $2m$ outer vertices $S = \{0, \dots, m-1\} \cup \{2m, \dots, 3m-1\}$. Exact summation gives
$$\sum_{i \in S} \operatorname{Tr}_{P_{3m}}(i) = \frac{20m^3 - 2m}{3}, \qquad W(P_{3m}) + \binom{2m+2}{3} = \frac{35m^3 + 12m^2 + m}{6}.$$
Subtracting yields exact cubic lower bounds that hold **simultaneously for both $U_{2m}^L(G)$ and $U_{2m}^Q(G)$**:

| Family | Valid Orders ($n = 3m, r = 2m$) | Exact Diagonal Excess $\sum_{i \in S} \operatorname{Tr}(i) - \left(W(G) + \binom{2m+2}{3}\right)$ | Lean Theorems ($D^L$ & $D^Q$) |
| :--- | :--- | :--- | :--- |
| Path $P_{3m}$ | **All $m \ge 3$ ($n \ge 9$)** | $\dfrac{5m^3 - 12m^2 - 5m}{6} > 0$ | `path_dl_cubic_disproof`, `path_dq_cubic_disproof` *(auxiliary for $D^Q$; paths excluded by (Q))* |
| Broom $B_{3m-2,2}$ (non-path tree) | **All $m \ge 4$ ($n \ge 12$)** | $\dfrac{5m^3 - 12m^2 - 17m + 18}{6} > 0$ | `broom_dl_cubic_disproof`, `broom_dq_cubic_disproof` |
| Lollipop $L_{3m-3,3}$ (non-tree unicyclic) | **All $m \ge 4$ ($n \ge 12$)** | $\dfrac{5m^3 - 12m^2 - 17m + 12}{6} > 0$ | `lollipop_dl_cubic_disproof`, `lollipop_dq_cubic_disproof` |

Since $B_{3m-2,2}$ is a **non-path tree** and $L_{3m-3,3}$ is a **non-tree unicyclic graph**, Theorem B **unconditionally refutes**:
1. Alhevaz–Baghipur–Ganie–Pirzada (2021)'s Distance Signless Laplacian conjecture (Q) for non-path connected graphs, with $\Omega(n^3)$ violation (`broom_dq_cubic_disproof` and `lollipop_dq_cubic_disproof`; `path_dq_cubic_disproof` is an auxiliary theorem since (Q) excludes paths);
2. The general-connected-graph formulation of the Distance Laplacian conjecture (L) (Zhou–Wang–Chai 2025; Huang 2026), with $\Omega(n^3)$ violation.

*(Separate analytic remark, not a stated Lean theorem and not computed by `scripts/verify_disproof.py`: asymptotically optimizing $r = \alpha n$ in the Schur diagonal bound on $P_n$ yields $\alpha = \sqrt{3} - 1 \approx 0.73205$ and asymptotic excess $\frac{3\sqrt{3}-5}{6} n^3 \approx 0.032692\, n^3$.)*

---

## 3. Computational & Exploratory Findings

### 3.1 Checks Reproduced by `scripts/verify_disproof.py`

Running `python3 scripts/verify_disproof.py` executes the following finite checks (not formalized in Lean 4; exact arithmetic vs. floating-point numerical checks are distinguished explicitly below):

1. **Sampled Orders of Theorems A and B:**
   - **Exact integer checks:** shortest-path distance matrices, vertex transmissions, Wiener indices, Theorem A Rayleigh integer margins ($n \in \{4,5,6,7,8,9,10,15,20,30\}$), and Theorem B exact integer diagonal excesses ($m = 3..11$).
   - **Floating-point numerical checks:** compares the exact lower bounds against NumPy `eigvalsh` partial eigenvalue sums for $D^L$ on all three families in Theorem A, and for both $D^L$ and $D^Q$ on brooms and lollipops in Theorem B (paths in Theorem B receive exact integer diagonal checks only).

2. **Exact Rational Ky Fan Variational Lower-Bound Certificates for 7 Small Counterexamples ($D^L$):**
   Starting from numerical eigenvector approximations to generate an explicit integer matrix $V \in \mathbb{Z}^{n \times r}$, `scripts/verify_disproof.py` evaluates $\operatorname{tr}((V^T V)^{-1} V^T D^L V) > W(G) + \binom{r+2}{3}$ in exact rational arithmetic (`fractions.Fraction`), certifying a strict lower bound on $U_r^L(G)$ (not the exact eigensum itself). The script also computes the integer characteristic polynomial via Faddeev–LeVerrier and checks its constant coefficient ($0$) and trace coefficient ($-2W$), without factoring the full polynomial:
   - $P_4$ ($n=4, \operatorname{diam}=3, r=2$): rational Ky Fan lower bound $807/53 > 14$ *(exact eigensum $U_2^L = 13 + \sqrt{5} \approx 15.2361$ by factoring the quadratic factor of $\det(xI - D^L)$)*.
   - $P_5$ ($n=5, \operatorname{diam}=4, r=3$): rational Ky Fan lower bound $1613/49 > 30$ *(exact eigensum $U_3^L = 33$)*.
   - Broom $B_{3,2} = S_{1,2}$ ($n=5, \operatorname{diam}=3, r=3$): rational Ky Fan lower bound $51283/1711 > 28$ *(exact eigensum $U_3^L = 30$)*.
   - Lollipop $L_{2,3}$ ($n=5, \operatorname{diam}=3, r=3$): rational Ky Fan lower bound $47861/1711 > 27$ *(exact eigensum $U_3^L = 28$)*.
   - Double star $S_{3,3}$ ($n=8, \operatorname{diam}=3, r=5$, tree): rational Ky Fan lower bound $1728169069/18535527 > 93$ (numerical $U_5^L \approx 93.2915$). *(Note: the Abstract of Mushtaq et al. 2026 states that (L) holds for all trees of diameter 3 as a corollary of their $n \ge 95$ theorem, omitting the $n \ge 95$ restriction; $S_{1,1}, S_{1,2}, S_{2,2}, S_{2,3}, S_{3,3}$ show it fails up to $n = 8$.)*
   - Sunlet $K_3 + [2,2,1]$ ($n=8, \operatorname{diam}=3, r=4$, unicyclic): rational Ky Fan lower bound $190514/2499 > 76$ (numerical $U_4^L \approx 76.3594$).
   - Uniform caterpillar $\mathrm{UC}(6,1)$ ($n=12, \operatorname{diam}=7, r=7$): rational Ky Fan lower bound $282280970444709/942162458105 > 290$ (numerical $U_7^L \approx 300.1092$).

3. **Finite Numerical Scans over the Graph Atlas ($3 \le n \le 7$) and All Non-Isomorphic Trees ($n = 4..12$):**
   Using floating-point NumPy eigenvalues (`eigvalsh`) and a violation threshold of $10^{-9}$ on the maximizing rank $r \in \{1, \dots, n\}$ per graph:
   - **Validation against Huang (`arXiv:2606.06945` v1) Theorem 4.8 (diameter-2 classification; Theorem 4.7 covers orders 6 and 7):** Among all connected diameter-2 graphs in the NetworkX Graph Atlas ($3 \le n \le 7$), the only violations detected are $K_{1,3}$ ($r=2$, excess $+1$) and $K_{1,4}$ ($r=3$, excess $+1$).
   - **2-connected Atlas graphs ($3 \le n \le 7$):** **0 out of 538** 2-connected graphs in the NetworkX Graph Atlas violate (L) above the $10^{-9}$ threshold (a finite numerical observation, not a theorem).
   - **Prevalence among small trees ($n = 4..12$):** $2/2$ ($n=4$), $3/3$ ($n=5$), $5/6$ ($n=6$), $10/11$ ($n=7$), $19/23$ ($n=8$), $38/47$ ($n=9$), $83/106$ ($n=10$), $172/235$ ($n=11$), and **$389/551$ (70.6%)** at $n=12$ violate (L) numerically.

### 3.2 Unbundled Exploratory Notes & Candidate Positive Structural Repair (Not Executed by `scripts/verify_disproof.py`)

The following observations come from separate exploratory experiments and analytical remarks not bundled into `scripts/verify_disproof.py`:

- **Smallest non-path $D^Q$ counterexample observed:** In separate numerical checks, the broom $B_{4,2}$ ($n=6, r=3$) already violates (Q) with $U_3^Q(B_{4,2}) - (W(B_{4,2}) + \binom{5}{3}) \approx +1.52384$.
- **Order-8 diameter-3 comparison:** Among diameter-3 graphs of order $n=8$, the sunlet $K_3 + [2,2,1]$ ($r=4$, excess $\approx +0.3594$) exhibits a larger numerical violation than the double star $S_{3,3}$ ($r=5$, excess $\approx +0.2915$).
- **Candidate positive structural repair — 2-connected graphs:** Alongside the bundled Atlas check (0/538 violations for $n \le 7$), separate exploratory numerical checks on cycles $C_n$ ($4 \le n \le 40$) and heuristic searches on additional 2-connected families (ladders, theta graphs, random ear-decomposition graphs, and simulated annealing) found no 2-connected violations of (L) (with equality at $C_4, r=2$). By Plesník's theorem (1984), every 2-connected graph of order $n$ satisfies
  $$W(G) \le W(C_n) = \frac{n}{2}\left\lfloor \frac{n^2}{4} \right\rfloor$$
  (for example, $W(C_9) = 90$), which rules out the path-like $\sim n^3/6$ Wiener index that drives Theorems A and B. While Plesník's Wiener bound alone does not rule out positive spectral excess in a 2-connected graph, testing whether (L) holds for **all 2-connected graphs** appears to be a natural open repair candidate.
