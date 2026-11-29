# Complete Mathematical Proof of All Six Conjectures of OEIS A400778

## 1. Problem Statement and Main Results

Let $m, n \ge 1$ be positive integers. Place an $m \times n$ grid of dots inside an $m \times n$ rectangular box partitioned into $mn$ unit cells $(r, c)$ ($0 \le r < m$, $0 \le c < n$), surrounded by reflecting boundary walls. There are
$$W(m, n) = (m - 1)n + m(n - 1)$$
internal walls between orthogonally adjacent cells. On each internal wall one may either place a double-sided mirror or leave it open. A light ray (mirror curve / kolam strand) traverses the $4mn$ half-edges (darts) by turning $90^\circ$ clockwise in even cells ($r + c \equiv 0 \pmod 2$) and $90^\circ$ counterclockwise in odd cells ($r + c \equiv 1 \pmod 2$), reflecting off any wall with a mirror (or boundary wall) and crossing any open internal wall.

**Definition (OEIS A400778, authored by Karan Sharma on November 9, 2026; OEIS revision #35 dated November 23, 2026).** Let $T(m, n)$ denote the number of subsets of internal walls (out of $2^{W(m,n)}$ configurations) for which the induced permutation on the $4mn$ darts consists of a **single closed loop** (a single cycle of length $4mn$).

We prove the following **Master Determinant Theorem**, from which all six conjecture groups of OEIS A400778 follow completely and unconditionally.

### Master Theorem (`A400778.T_master`)

For all $m, n \ge 1$, let
$$O_{\mathrm{int}}(m, n) = \{(R, C) \in \{1, \dots, m - 1\} \times \{1, \dots, n - 1\} : R + C \equiv 1 \pmod 2\}$$
be the set of internal odd-parity grid corners, and let $L_O(m, n)$ be the $|O_{\mathrm{int}}(m, n)| \times |O_{\mathrm{int}}(m, n)|$ grounded diagonal-neighbor Laplacian:
$$(L_O(m, n))_{u, v} = \begin{cases} 4 & \text{if } u = v, \\ -1 & \text{if } |R_u - R_v| = 1 \text{ and } |C_u - C_v| = 1, \\ 0 & \text{otherwise.} \end{cases}$$
Then
$$T(m, n) = 4^{\lfloor ((m - 1)(n - 1) + 1) / 2 \rfloor} \cdot \det L_O(m, n).$$

### Resolution of All Six OEIS A400778 Conjectures (ALL TRUE)

Let $g_k(p)$ denote the linear recurrence sequence
$$g_0(p) = 0, \qquad g_1(p) = 1, \qquad g_{k+2}(p) = 4 g_{k+1}(p) - p g_k(p).$$

1. **Symmetry, Row 1, and Conjecture 1 (`T_symm`, `T_one_left`, `T_two_eq`)**:
   For all $m, n \ge 1$, $T(m, n) = T(n, m)$. For all $k \ge 1$:
   $$T(1, k) = 1, \qquad T(2, k) = 4^{k - 1}.$$
   *(Row 1 is stated separately on OEIS; row 2 is Conjecture 1.)*
2. **Conjecture 2 (`T_three_eq`)**: For all $k \ge 1$,
   $$T(3, k) = 4^{k - 1} \cdot \mathrm{A001353}(k) = 4^{k - 1} \cdot g_k(1),$$
   where $\mathrm{A001353}(0) = 0$, $\mathrm{A001353}(1) = 1$, $\mathrm{A001353}(k+2) = 4\,\mathrm{A001353}(k+1) - \mathrm{A001353}(k)$.
3. **Conjecture 3 (`T_four_closed`, `T_four_rec`)**: For all $k \ge 1$, $T(4, k) = 16^{k - 1} g_k(2)$ (additional closed form), and for all $k \ge 3$ (strengthening OEIS's $k \ge 4$):
   $$T(4, k) = 64\,T(4, k - 1) - 512\,T(4, k - 2).$$
4. **Conjecture 4 (`det_oddInt_five_R5`, `T_five_rec`)**: In $R_5 = \mathbb{Z}[\alpha]/(\alpha^2 - 3\alpha + 1)$ with $\beta = 3 - \alpha$, $T(5, k) = 16^{k - 1} g_k(\alpha) g_k(\beta)$ for all $k \ge 1$, and for all $k \ge 5$ (strengthening OEIS's $k \ge 6$):
   $$T(5, k) = 256\,T(5, k - 1) - 11776\,T(5, k - 2) + 65536\,T(5, k - 3) - 65536\,T(5, k - 4).$$
5. **Conjecture 5 (`T_six_closed`, `T_six_rec`)**: For all $k \ge 1$, $T(6, k) = 64^{k - 1} g_k(3) g_k(1)$ (additional closed form), and for all $k \ge 5$ (strengthening OEIS's $k \ge 6$):
   $$T(6, k) = 1024\,T(6, k - 1) - 237568\,T(6, k - 2) + 12582912\,T(6, k - 3) - 150994944\,T(6, k - 4).$$
6. **Conjecture 6 (`T_upper_bound`, `T_upper_bound_eq_iff`)**: For all $m, n \ge 1$,
   $$T(m, n) \le 4^{(m - 1)(n - 1)},$$
   with equality **if and only if** $m \le 2$ or $n \le 2$.

---

## 2. Proof of the Master Theorem (Four Exact Determinant Reductions)

### Link 1: Mirror Curves $\leftrightarrow$ Eulerian Circuits via BEST Theorem (`A400778/BestTheorem.lean`, `A400778/MirrorCurve.lean`)

Construct the directed **wall digraph** $G_{\mathrm{wall}}(m, n)$ whose vertices are all $N_A + 1 = (m+1)n + m(n+1)$ grid walls (both boundary and internal). Each unit cell $(r, c)$ contributes a directed 4-cycle on its four surrounding walls:
- clockwise $(\text{N} \to \text{E} \to \text{S} \to \text{W} \to \text{N})$ if $r + c$ is even,
- counterclockwise $(\text{N} \to \text{W} \to \text{S} \to \text{E} \to \text{N})$ if $r + c$ is odd.

Every boundary wall has $\deg^+ = \deg^- = 1$, and every internal wall has $\deg^+ = \deg^- = 2$. Thus $G_{\mathrm{wall}}(m, n)$ is a $(1, 2)$-balanced simple loopless digraph. At each internal wall, there are exactly $2! = 2$ local bijections between its two incoming arcs and two outgoing arcs: one corresponds to placing a mirror (reflecting both strands), the other to leaving the wall open (crossing both strands). Hence mirror placements are in exact bijection with local edge-pairings at vertices of $G_{\mathrm{wall}}(m, n)$, and a placement yields a single closed loop if and only if the induced permutation on the $4mn$ arcs is a single Eulerian circuit.

Because every vertex $v$ of $G_{\mathrm{wall}}(m, n)$ has $\deg^+(v) \in \{1, 2\}$, we have $\prod_v (\deg^+(v) - 1)! = 1$. By the **BEST theorem** for $(1, 2)$-balanced simple loopless digraphs combined with Tutte's directed Matrix-Tree Theorem (`A400778/MatrixTree.lean`, `A400778/BestTheorem.lean`),
$$T(m, n) = \det L_{\mathrm{out}}(G_{\mathrm{wall}}(m, n)),$$
where $L_{\mathrm{out}}(G_{\mathrm{wall}}(m, n))$ is the $N_A \times N_A$ reduced out-Laplacian deleting the root wall $r_A$ (the vertical boundary wall on column $0$ between corners $(1, 0)$ and $(0, 0)$).

### Link 2: Rooted Scaled-Sylvester Line-Digraph Reduction (`A400778/KnuthSchur.lean:1639`, `det_wall_eq_pow2_det_grid`)

Define the directed **corner digraph** $K_{m, n}$ on the $N_V + 1 = (m+1)(n+1)$ lattice corners $V = \{0, \dots, m\} \times \{0, \dots, n\}$, rooted at $r_V = (0, 0)$, with arcs oriented by parity:
- Every even corner $(R, C)$ ($R + C \equiv 0 \pmod 2$) sends **horizontal** arcs to its adjacent horizontal neighbors $(R, C \pm 1)$ in $V$, so its out-degree is $d^+(R, C) = 2$ if $0 < C < n$ and $1$ if $C \in \{0, n\}$.
- Every odd corner $(R, C)$ ($R + C \equiv 1 \pmod 2$) sends **vertical** arcs to its adjacent vertical neighbors $(R \pm 1, C)$ in $V$, so its out-degree is $d^+(R, C) = 2$ if $0 < R < m$ and $1$ if $R \in \{0, m\}$.

*(Note: unlike $G_{\mathrm{wall}}(m, n)$, the corner digraph $K_{m, n}$ is **not** balanced at boundary corners—for instance, on $2 \times 2$, corner $(1, 0)$ has two outgoing vertical arcs and one incoming horizontal arc. We therefore do **not** invoke a balanced line-digraph degree-product formula; instead we prove the exact rooted determinant relation directly over $\mathbb{Z}$ via the scaled Sylvester identity.)*

Each grid wall corresponds canonically to a unique directed arc $a = (\operatorname{tail}(a) \to \operatorname{head}(a))$ of $K_{m, n}$, and $G_{\mathrm{wall}}(m, n)$ is the exact line digraph of $K_{m, n}$: an arc $a \to b$ exists in $G_{\mathrm{wall}}(m, n)$ if and only if $\operatorname{head}(a) = \operatorname{tail}(b)$ in $K_{m, n}$. Under our root choice, $r_A = ((1, 0) \to (0, 0))$ is the **unique** arc of $K_{m, n}$ with head $r_V = (0, 0)$ (since $(0, 0)$ is even, its two incident grid segments are $((0,0) \to (0,1))$ outgoing horizontally and $((1,0) \to (0,0))$ incoming vertically). Consequently, every non-root wall $a \in A' = A \setminus \{r_A\}$ satisfies $\operatorname{head}(a) \in V' = V \setminus \{r_V\}$, and its out-degree in $G_{\mathrm{wall}}$ equals the out-degree of its head in $K_{m, n}$:
$$d^+_{G_{\mathrm{wall}}}(a) = d^+_{K_{m,n}}(\operatorname{head}(a)) \in \{1, 2\}.$$

Define the diagonal scaling vectors $d_A : A' \to \{1, 2\}$ and $d_V : V' \to \{1, 2\}$ by
$$d_A(a) = \begin{cases} 1 & \text{if } d^+_{G_{\mathrm{wall}}}(a) = 2, \\ 2 & \text{if } d^+_{G_{\mathrm{wall}}}(a) = 1, \end{cases} \qquad d_V(v) = \begin{cases} 1 & \text{if } d^+_{K_{m,n}}(v) = 2, \\ 2 & \text{if } d^+_{K_{m,n}}(v) = 1, \end{cases}$$
so $d_A(a) = d_V(\operatorname{head}(a))$ for all $a \in A'$. Define the incidence matrices $X \in \mathbb{Z}^{N_A \times N_V}$ and $Y \in \mathbb{Z}^{N_V \times N_A}$ by
$$X_{a, v} = d_A(a) \cdot \mathbf{1}_{\operatorname{head}(a) = v}, \qquad Y_{v, a} = \mathbf{1}_{\operatorname{tail}(a) = v}.$$
Because $G_{\mathrm{wall}}$ is loopless and $K_{m, n}$ is simple and loopless, direct entrywise evaluation verifies two exact integer matrix identities (`hXY`, `hYX` in `KnuthSchur.lean:1663–1739`):
$$2 I_{N_A} - X Y = \operatorname{diag}(d_A)\, L_{\mathrm{out}}(G_{\mathrm{wall}}(m, n)), \qquad 2 I_{N_V} - Y X = L_{\mathrm{out}}(K_{m, n})\, \operatorname{diag}(d_V),$$
where $L_{\mathrm{out}}(K_{m, n})$ is the $N_V \times N_V$ reduced out-Laplacian of $K_{m, n}$ deleting $r_V = (0, 0)$. Applying the scaled Sylvester determinant identity (`det_scaled_sylvester` with $c = 2$),
$$2^{N_A} \det(2 I_{N_V} - Y X) = 2^{N_V} \det(2 I_{N_A} - X Y),$$
gives
$$2^{N_A} \left(\prod_{v \in V'} d_V(v)\right) \det L_{\mathrm{out}}(K_{m, n}) = 2^{N_V} \left(\prod_{a \in A'} d_A(a)\right) \det L_{\mathrm{out}}(G_{\mathrm{wall}}(m, n)).$$
Counting the degree-$1$ non-root walls and degree-$1$ non-root corners directly (`count_deg1_walls`, `count_deg1_gridV`):
- Every boundary wall except the root $r_A$ has out-degree $1$, while every internal wall has out-degree $2$, so $|\{a \in A' : d_A(a) = 2\}| = 2m + 2n - 1$.
- Among non-root corners $V'$, the corners with $d^+(v) = 1$ are the even corners with $C \in \{0, n\}$ (excluding $(0, 0)$) and the odd corners with $R \in \{0, m\}$, totaling $|\{v \in V' : d_V(v) = 2\}| = m + n + 1$.

With $N_A = (m+1)n + m(n+1) - 1 = 2mn + m + n - 1$ and $N_V = (m+1)(n+1) - 1 = mn + m + n$, the exponent arithmetic is
$$N_A + (m + n + 1) = \bigl(N_V + (2m + 2n - 1)\bigr) + (m - 1)(n - 1).$$
Cancelling the nonzero integer $2^{N_V + 2m + 2n - 1}$ yields
$$\det L_{\mathrm{out}}(G_{\mathrm{wall}}(m, n)) = 2^{(m - 1)(n - 1)} \det L_{\mathrm{out}}(K_{m, n}).$$

### Link 3: Bipartite Schur Complement onto Even Corners (`A400778/KnuthSchur.lean:2160, 2277`)

Partition the $N_V$ non-root corners $V'$ into the $n_E$ non-root even corners $E' = \{(R, C) \in V' : R + C \equiv 0 \pmod 2\}$ and the $n_O$ odd corners $O_{\mathrm{all}} = \{(R, C) \in V' : R + C \equiv 1 \pmod 2\}$ ($n_E + n_O = N_V$). Since every arc of $K_{m, n}$ connects an even corner to an odd corner, permuting $L_{\mathrm{out}}(K_{m, n})$ by $(E', O_{\mathrm{all}})$ yields the bipartite block matrix
$$M = \begin{pmatrix} L_{EE} & L_{EO} \\ L_{OE} & L_{OO} \end{pmatrix}, \qquad \det M = \det L_{\mathrm{out}}(K_{m, n}),$$
where $L_{EE} = \operatorname{diag}(d_E)$ and $L_{OO} = \operatorname{diag}(d_O)$ are diagonal out-degree matrices.

By the ordinary Schur-complement determinant identity,
$$\det M = \det(L_{OO}) \det(S), \qquad S = L_{EE} - L_{EO} L_{OO}^{-1} L_{OE}.$$
To work purely over $\mathbb{Z}$ without division, define $\tilde{d}_O : O_{\mathrm{all}} \to \{1, 2\}$ by
$$\tilde{d}_O(w) = \begin{cases} 1 & \text{if } 0 < R_w < m, \\ 2 & \text{if } R_w \in \{0, m\}, \end{cases}$$
so that $\tilde{d}_O(w) \cdot d_O(w) = 2$ for every $w \in O_{\mathrm{all}}$, i.e., $\operatorname{diag}(\tilde{d}_O) L_{OO} = 2 I_{n_O}$. Left-multiplying $M$ by the upper block-triangular matrix
$$P = \begin{pmatrix} 2 I_{n_E} & -L_{EO}\operatorname{diag}(\tilde{d}_O) \\ 0 & I_{n_O} \end{pmatrix}, \qquad \det P = 2^{n_E},$$
gives the lower block-triangular product
$$P M = \begin{pmatrix} 2 L_{EE} - L_{EO}\operatorname{diag}(\tilde{d}_O) L_{OE} & 0 \\ L_{OE} & L_{OO} \end{pmatrix} = \begin{pmatrix} 2 S & 0 \\ L_{OE} & L_{OO} \end{pmatrix}.$$

Now define the $n_E \times n_E$ **even-corner full diagonal-neighbor Laplacian** $L(G_{\mathrm{even}}^{\mathrm{full}}(m, n))$ on $E'$:
- diagonal entry at $u = (R_u, C_u) \in E'$ equals the number of grid cells incident to $u$ ($4$ if $0 < R_u < m$ and $0 < C_u < n$; $2$ on a non-corner side; $1$ at a grid corner),
- off-diagonal entry at $(u, u')$ is $-1$ if $|R_u - R_{u'}| = 1$ and $|C_u - C_{u'}| = 1$, and $0$ otherwise.

Also define the row-scaling vector $d_{E, \mathrm{row}} : E' \to \{1, 2\}$ by
$$d_{E, \mathrm{row}}(u) = \begin{cases} 1 & \text{if } 0 < R_u < m, \\ 2 & \text{if } R_u \in \{0, m\}. \end{cases}$$
For any $u, u' \in E'$, a term $(L_{EO})_{u, w} \tilde{d}_O(w) (L_{OE})_{w, u'}$ is nonzero if and only if $w$ is a horizontal neighbor of $u$ ($R_w = R_u$, $|C_u - C_w| = 1$) and $u'$ is a vertical neighbor of $w$ ($C_w = C_{u'}$, $|R_w - R_{u'}| = 1$), which uniquely forces $w = (R_u, C_{u'})$ and $|R_u - R_{u'}| = |C_u - C_{u'}| = 1$; in that case $\tilde{d}_O(w) = d_{E, \mathrm{row}}(u)$ since $R_w = R_u$. On the diagonal ($u = u'$), $2 d_E(u) = d_{E, \mathrm{row}}(u) \cdot \deg_{G_{\mathrm{even}}^{\mathrm{full}}}(u)$ in all four cases of $(0 < R_u < m)$ vs. $(0 < C_u < n)$. This establishes the exact matrix identity (`hSchur`, `KnuthSchur.lean:2278`):
$$2 S = 2 L_{EE} - L_{EO}\operatorname{diag}(\tilde{d}_O) L_{OE} = \operatorname{diag}(d_{E, \mathrm{row}})\, L(G_{\mathrm{even}}^{\mathrm{full}}(m, n)).$$
*(For example, at $m = n = 1$, $E' = \{(1, 1)\}$ has $R = m = 1$, so $d_{E, \mathrm{row}} = [2]$, $S = [1]$, $L_E = [1]$, and $2 S = [2] = \operatorname{diag}(d_{E, \mathrm{row}}) L_E$.)*

Let $e_{\mathrm{mid}} = |\{u \in E' : 0 < R_u < m\}|$, $e_{\mathrm{bdR}} = |\{u \in E' : R_u \in \{0, m\}\}|$, and $o_{\mathrm{mid}} = |\{w \in O_{\mathrm{all}} : 0 < R_w < m\}|$. Then $e_{\mathrm{mid}} + e_{\mathrm{bdR}} = n_E$, $\det\operatorname{diag}(d_{E, \mathrm{row}}) = 2^{e_{\mathrm{bdR}}}$, and $\det L_{OO} = 2^{o_{\mathrm{mid}}}$. Taking $\det(P M)$ gives
$$2^{e_{\mathrm{mid}} + e_{\mathrm{bdR}}} \det L_{\mathrm{out}}(K_{m, n}) = 2^{e_{\mathrm{bdR}}} \cdot 2^{o_{\mathrm{mid}}} \det L(G_{\mathrm{even}}^{\mathrm{full}}(m, n)).$$
Cancelling $2^{e_{\mathrm{bdR}}}$ yields (`det_grid_schur`, `KnuthSchur.lean:2160`):
$$2^{e_{\mathrm{mid}}} \det L_{\mathrm{out}}(K_{m, n}) = 2^{o_{\mathrm{mid}}} \det L(G_{\mathrm{even}}^{\mathrm{full}}(m, n)).$$
Finally, let $|E_{\mathrm{int}}(m, n)| = \lfloor ((m - 1)(n - 1) + 1) / 2 \rfloor$. A direct induction on $m - 1$ (`parity_mid_identity`) proves
$$(m - 1)(n - 1) + o_{\mathrm{mid}} = e_{\mathrm{mid}} + 2 |E_{\mathrm{int}}(m, n)|.$$
Combining Link 2 with `det_grid_schur` and cancelling $2^{e_{\mathrm{mid}}}$ gives (`det_wall_eq_pow4_det_evenFull`, `KnuthSchur.lean:2524`):
$$\det L_{\mathrm{out}}(G_{\mathrm{wall}}(m, n)) = 4^{|E_{\mathrm{int}}(m, n)|} \det L(G_{\mathrm{even}}^{\mathrm{full}}(m, n)).$$

### Link 4: Planar Duality via Unimodular Complementary Pivot Minors (`A400778/PlanarDuality.lean:767`, `det_evenFull_eq_det_oddInt`)

Every unit grid square $(r, c) \in \{0, \dots, m - 1\} \times \{0, \dots, n - 1\}$ contains two perpendicular diagonals: one connecting its two even corners (an edge of $G_{\mathrm{even}}^{\mathrm{full}}(m, n)$, with free boundary and root $(0, 0)$) and one connecting its two odd corners. Deleting all odd boundary corners ($R \in \{0, m\}$ or $C \in \{0, n\}$) wires the entire boundary of the odd diagonal graph to a single ground vertex, leaving the grounded diagonal-neighbor Laplacian $L_O(m, n)$ on the $k_O = |O_{\mathrm{int}}(m, n)|$ internal odd corners (each of degree $4$, with $-1$ between diagonally adjacent vertices inside $O_{\mathrm{int}}$, and every edge from $O_{\mathrm{int}}$ to an odd boundary corner contributing to the diagonal degree $4$ without an off-diagonal entry in $L_O$).

We prove $\det L(G_{\mathrm{even}}^{\mathrm{full}}(m, n)) = \det L_O(m, n)$ purely algebraically over $\mathbb{Z}$ via separation-of-variables incidence matrices and unimodular complementary pivot minors:

1. **Signed incidence matrices.** Define the 1D indicator and sign functions
   $$\mathrm{ind}(X, x) = \begin{cases} 1 & \text{if } x \in \{X - 1, X\}, \\ 0 & \text{otherwise}, \end{cases} \qquad \mathrm{sgn}(X, x) = \begin{cases} -1 & \text{if } x = X, \\ +1 & \text{if } x + 1 = X, \\ 0 & \text{otherwise}. \end{cases}$$
   Define $B_E \in \mathbb{Z}^{n_E \times mn}$ (rows indexed by $E'$, columns by unit squares $(r, c)$) and $B_O \in \mathbb{Z}^{k_O \times mn}$ (rows indexed by $O_{\mathrm{int}}$, columns by unit squares $(r, c)$) by
   $$(B_E)_{(R, C), (r, c)} = \mathrm{ind}(R, r)\,\mathrm{sgn}(C, c), \qquad (B_O)_{(R, C), (r, c)} = \mathrm{sgn}(R, r)\,\mathrm{ind}(C, c).$$
   Direct 1D summation (`sum_indAdj_indAdj`, `sum_sgnAdj_sgnAdj`, `sum_indAdj_sgnAdj`) proves the three exact integer Gram and orthogonality identities:
   $$B_E B_E^T = L(G_{\mathrm{even}}^{\mathrm{full}}(m, n)), \qquad B_O B_O^T = L_O(m, n), \qquad B_E B_O^T = 0.$$

2. **Complementary square partition $(S, \bar{S})$ and vertex orderings.** Partition the $mn$ unit squares into two disjoint sets (`sum_squares_partition`, so $n_E + k_O = mn$):
   - $\bar{S} = \{(r, c) : 0 < r < m,\; 0 < c < n,\; r + c \equiv 1 \pmod 2\}$ of size $k_O$, paired bijectively with $O_{\mathrm{int}}$ via $(R, C) \mapsto (R, C)$ and ordered in **increasing** order of $R + C$ (`oddSorted`).
   - $S = (\{0, \dots, m - 1\} \times \{0, \dots, n - 1\}) \setminus \bar{S}$ of size $n_E$, paired bijectively with $E'$ via
     $$(R, C) \mapsto \begin{cases} (R - 1, C - 1) & \text{if } R > 0 \text{ and } C > 0, \\ (0, C - 1) & \text{if } R = 0, \\ (R - 1, 0) & \text{if } C = 0, \end{cases}$$
     and ordered in **decreasing** order of $\rho(R, C) = 2(R + C) + \mathbf{1}_{R = 0 \lor C = 0}$ (`evenSorted`).

3. **Unimodular complementary pivot minors.** Splitting the columns of $B_E$ and $B_O$ by $(S, \bar{S})$ gives $B_E = \begin{pmatrix} B_{E, S} & B_{E, \bar{S}} \end{pmatrix}$ and $B_O = \begin{pmatrix} B_{O, S} & B_{O, \bar{S}} \end{pmatrix}$, and reindexing rows to `evenSorted` / `oddSorted` gives $L_{E, s} = B_{E, S} B_{E, S}^T + B_{E, \bar{S}} B_{E, \bar{S}}^T$ and $L_{O, s} = B_{O, S} B_{O, S}^T + B_{O, \bar{S}} B_{O, \bar{S}}^T$ with $B_{E, S} B_{O, S}^T + B_{E, \bar{S}} B_{O, \bar{S}}^T = 0$.

   Under these orderings, **both complementary square pivot minors** $B_{E, S} \in \mathbb{Z}^{n_E \times n_E}$ and $B_{O, \bar{S}} \in \mathbb{Z}^{k_O \times k_O}$ are **lower triangular** with diagonal entries in $\{\pm 1\}$ (specifically $(B_{E, S})_{i, i} \in \{\pm 1\}$ and $(B_{O, \bar{S}})_{i, i} = -1$). Hence both pivot minors are unimodular:
   $$(\det B_{E, S})^2 = 1, \qquad (\det B_{O, \bar{S}})^2 = 1.$$
   *(Note: it is these complementary pivot minors $B_{E, S}$ and $B_{O, \bar{S}}$—not the stacked matrix $\binom{B_E}{B_O}$—that are unimodular; on $3 \times 3$, $\det L_E = \det L_O = 15$, so $|\det \binom{B_E}{B_O}| = 15$, not $1$.)*

4. **Two block-triangular products and Sylvester equality.** Because $B_{E, S}$ is lower triangular with $\pm 1$ diagonal, forward substitution (`exists_left_inv_lowerTriangular_unitDiag`) produces an integer left inverse $A_{\mathrm{inv}} \in \mathbb{Z}^{n_E \times n_E}$ satisfying $A_{\mathrm{inv}} B_{E, S} = I_{n_E}$ and $(\det A_{\mathrm{inv}})^2 = 1$. Define $U = A_{\mathrm{inv}} B_{E, \bar{S}} \in \mathbb{Z}^{n_E \times k_O}$.
   - **First product (even Gram matrix):**
     $$A_{\mathrm{inv}} L_{E, s} A_{\mathrm{inv}}^T = A_{\mathrm{inv}} B_{E, S} B_{E, S}^T A_{\mathrm{inv}}^T + A_{\mathrm{inv}} B_{E, \bar{S}} B_{E, \bar{S}}^T A_{\mathrm{inv}}^T = I_{n_E} + U U^T.$$
   - **Second product (odd Gram matrix via orthogonality):** Left-multiplying $B_{E, S} B_{O, S}^T + B_{E, \bar{S}} B_{O, \bar{S}}^T = 0$ by $A_{\mathrm{inv}}$ gives $B_{O, S}^T = -U B_{O, \bar{S}}^T$, i.e., $B_{O, S} = -B_{O, \bar{S}} U^T$. Substituting into $L_{O, s}$ yields
     $$L_{O, s} = B_{O, \bar{S}} U^T U B_{O, \bar{S}}^T + B_{O, \bar{S}} B_{O, \bar{S}}^T = B_{O, \bar{S}}\,(I_{k_O} + U^T U)\,B_{O, \bar{S}}^T.$$
   Taking determinants in both identities (using $(\det A_{\mathrm{inv}})^2 = 1$ and $(\det B_{O, \bar{S}})^2 = 1$) and applying `det_scaled_sylvester` with $c = 1$, $X = U$, $Y = -U^T$ yields
   $$\det L(G_{\mathrm{even}}^{\mathrm{full}}(m, n)) = \det L_{E, s} = \det(I_{n_E} + U U^T) = \det(I_{k_O} + U^T U) = \det L_{O, s} = \det L_O(m, n).$$

Combining Links 1–4 establishes the **Master Theorem**:
$$T(m, n) = 4^{|E_{\mathrm{int}}(m, n)|} \det L_O(m, n).$$
Transposing grid coordinates $(R, C) \mapsto (C, R)$ preserves both $|E_{\mathrm{int}}(m, n)|$ and $L_O(m, n)$ up to simultaneous row/column permutation, proving **symmetry** $T(m, n) = T(n, m)$ (`T_symm`).

---

## 3. Proofs of All Six Conjectures (`A400778/Conjectures.lean`)

### Conjecture 6 & Conjecture 1 (Universal Upper Bound, Equality Characterization, and Rows $m = 1, 2$)

Observe that $L_O(m, n)$ is itself the reduced out-Laplacian of a weighted digraph $H_O(m, n)$ on $O_{\mathrm{int}}(m, n) \cup \{\text{root}\}$ where every vertex $u \in O_{\mathrm{int}}$ has total out-weight exactly $4$ (weight $1$ to each diagonal neighbor in $O_{\mathrm{int}}$, and the remaining $4 - \deg_{O_{\mathrm{int}}}(u)$ weight directly to the root). By the directed Matrix-Tree Theorem (`MatrixTree.lean`):
$$\det L_O(m, n) = \sum_{\substack{f : O_{\mathrm{int}} \to O_{\mathrm{int}} \cup \{\text{root}\} \\ f \text{ is a spanning arborescence}}} w(f) \le \sum_{f : O_{\mathrm{int}} \to O_{\mathrm{int}} \cup \{\text{root}\}} w(f) = 4^{|O_{\mathrm{int}}(m, n)|}.$$
Since $|E_{\mathrm{int}}(m, n)| + |O_{\mathrm{int}}(m, n)| = (m - 1)(n - 1)$, multiplying by $4^{|E_{\mathrm{int}}|}$ yields **Conjecture 6a**:
$$T(m, n) \le 4^{|E_{\mathrm{int}}(m, n)| + |O_{\mathrm{int}}(m, n)|} = 4^{(m - 1)(n - 1)}.$$

For the **equality characterization (Conjecture 6b)**:
- If $m \le 2$ or $n \le 2$, then no two vertices in $O_{\mathrm{int}}(m, n)$ can satisfy $|R_1 - R_2| = |C_1 - C_2| = 1$ (since either $R \in \{1\}$ or $C \in \{1\}$, or $O_{\mathrm{int}} = \emptyset$). Hence $L_O(m, n) = 4 I_{|O_{\mathrm{int}}|}$, giving $\det L_O = 4^{|O_{\mathrm{int}}|}$ and $T(m, n) = 4^{(m - 1)(n - 1)}$. In particular:
  $$T(1, k) = 4^0 = 1, \qquad T(2, k) = 4^{k - 1} \qquad (\textbf{Row 1 \& Conjecture 1}).$$
- If $m \ge 3$ and $n \ge 3$, then both $(1, 2)$ and $(2, 1)$ belong to $O_{\mathrm{int}}(m, n)$ and are diagonal neighbors of each other. Choosing $f(1, 2) = (2, 1)$, $f(2, 1) = (1, 2)$, and any positive-weight outgoing arc at every other vertex of $O_{\mathrm{int}}$ produces a function $f$ of strictly positive weight that contains a $2$-cycle and is therefore **not** an arborescence. Thus $\det L_O(m, n) < 4^{|O_{\mathrm{int}}(m, n)|}$, so $T(m, n) < 4^{(m - 1)(n - 1)}$. $\square$

---

### Universal Tridiagonal & Hadamard-Product Lemmas

For any commutative ring $R$ and any $d, p \in R$:
1. **Alternating Tridiagonal Determinant (`det_tridiag`)**: Let $T_n(d; u, \ell)$ be the $n \times n$ tridiagonal matrix with $d$ on the main diagonal, $u(i)$ at $(i, i+1)$, and $\ell(i)$ at $(i+1, i)$. Whenever $u(i)\ell(i) = p$ for all $i$, Laplace expansion along the last row gives
   $$\det T_n(d; u, \ell) = g_{n+1}(p).$$
2. **Hadamard-Product Order-4 Recurrence (`tridiagSeq_hadamard_rec`)**: For any $p_1, p_2 \in R$, let $u_k = g_k(p_1)$, $v_k = g_k(p_2)$, $w_k = u_k v_k$, $s = p_1 + p_2$, $q = p_1 p_2$. Eliminating the auxiliary cross-sequences $Y_k = p_2 u_{k+1} v_k + p_1 u_k v_{k+1}$ and $Z_k = u_{k+1} v_k + u_k v_{k+1}$ yields the universal order-4 linear recurrence over **any** commutative ring $R$:
   $$w_{k+4} - 16 w_{k+3} + (16s - 2q) w_{k+2} - 16q w_{k+1} + q^2 w_k = 0.$$

---

### Conjecture 2 ($m = 3$)

For $m = 3$, $O_{\mathrm{int}}(3, k)$ has $k - 1$ vertices: one in each column $C \in \{1, \dots, k - 1\}$, at row $R = 2$ if $C$ is odd and $R = 1$ if $C$ is even. Consecutive columns differ by $\pm 1$ in both $R$ and $C$, so $L_O(3, k) = T_{k-1}(4; -1, -1)$. By `det_tridiag` with $p = (-1)(-1) = 1$:
$$\det L_O(3, k) = g_k(1) = \mathrm{A001353}(k).$$
Since $|E_{\mathrm{int}}(3, k)| = \lfloor (2(k-1) + 1)/2 \rfloor = k - 1$, the Master Theorem gives
$$T(3, k) = 4^{k - 1} \mathrm{A001353}(k). \qquad \square$$

---

### Conjecture 3 ($m = 4$)

For $m = 4$, let $n = k - 1$ and $c = \lfloor n / 2 \rfloor$. Partition $O_{\mathrm{int}}(4, k)$ (size $n + c$) into:
- Block 1 ($j \in \{0, \dots, n - 1\}$): $(2, j+1)$ if $j$ is even, $(1, j+1)$ if $j$ is odd.
- Block 2 ($s \in \{0, \dots, c - 1\}$): $(3, 2s+2)$.

Define the $n \times c$ even-column adjacency matrix $W$ and odd-index selector matrix $U$ by
$$W_{i, s} = \begin{cases} -1 & \text{if } i \in \{2s, 2s + 2\}, \\ 0 & \text{otherwise}, \end{cases} \qquad U_{i, s} = \begin{cases} 1 & \text{if } i = 2s + 1, \\ 0 & \text{otherwise}. \end{cases}$$
Note $U^T U = I_c$. In this ordering, $L_O(4, k) = \begin{pmatrix} A & W \\ W^T & 4 I_c \end{pmatrix}$ where $A = T_n(4; -1, -1)$. Set
$$P_4 = \begin{pmatrix} I_n & U \\ U^T & -I_c \end{pmatrix}, \qquad D_4 = \begin{pmatrix} T_2 & 0 \\ 0 & 4 I_c \end{pmatrix},$$
where $T_2 = T_n(4; u_2, \ell_2)$ has $u_2(j) = -1$ ($j$ even) / $-2$ ($j$ odd) and $\ell_2(j) = -2$ ($j$ even) / $-1$ ($j$ odd), so $u_2(j) \ell_2(j) = 2$ for all $j$.

1. Left-multiplying $P_4$ by $\begin{pmatrix} I_n & 0 \\ -U^T & I_c \end{pmatrix}$ ($\det = 1$) gives $\begin{pmatrix} I_n & U \\ 0 & -2 I_c \end{pmatrix}$, so $\det P_4 = (-2)^c \ne 0$.
2. Direct block multiplication verifies $P_4 L_O(4, k) = D_4 P_4$.

Taking determinants and cancelling $\det P_4 \ne 0$ in $\mathbb{Z}$ gives
$$\det L_O(4, k) = 4^c \det T_2 = 4^{\lfloor (k-1)/2 \rfloor} g_k(2).$$
Since $|E_{\mathrm{int}}(4, k)| + \lfloor (k-1)/2 \rfloor = \lfloor (3(k-1)+1)/2 \rfloor + \lfloor (k-1)/2 \rfloor = 2(k-1)$, we obtain
$$T(4, k) = 4^{2(k-1)} g_k(2) = 16^{k-1} g_k(2).$$
Multiplying $g_k(2) = 4 g_{k-1}(2) - 2 g_{k-2}(2)$ by $16^{k-1}$ yields for all $k \ge 3$:
$$T(4, k) = 64\,T(4, k - 1) - 512\,T(4, k - 2). \qquad \square$$

---

### Conjecture 4 ($m = 5$, Purely Algebraic over $R_5 = \mathbb{Z}[\alpha]/(\alpha^2 - 3\alpha + 1)$)

For $m = 5$, let $n = k - 1$. Partition $O_{\mathrm{int}}(5, k)$ (size $2n$) into:
- Block 1 ($j \in \{0, \dots, n - 1\}$): $(2, j+1)$ if $j$ is even, $(1, j+1)$ if $j$ is odd.
- Block 2 ($j \in \{0, \dots, n - 1\}$): $(4, j+1)$ if $j$ is even, $(3, j+1)$ if $j$ is odd.

Then $L_O(5, k) = \begin{pmatrix} A & B \\ C & A \end{pmatrix}$ where $B_{i,j} = -1$ iff $i$ is even and $|i-j|=1$, and $C_{i,j} = -1$ iff $i$ is odd and $|i-j|=1$.

Work in the commutative quadratic ring $R_5 = \mathbb{Z}[\alpha]/(\alpha^2 - 3\alpha + 1)$ (no floating point or real numbers needed). As an abelian group, $R_5 = \mathbb{Z} \oplus \mathbb{Z}\alpha$ is a **free $\mathbb{Z}$-module** with basis $\{1, \alpha\}$, so multiplication by any nonzero integer $c \in \mathbb{Z}$ acts componentwise as $c(x + y\alpha) = (cx) + (cy)\alpha$ and is therefore **injective** (`R5.mul_ofInt_cancel`). Let $\beta = 3 - \alpha$ and $\delta = 3 - 2\alpha$. Since $\delta^2 = 5 \in \mathbb{Z}$, multiplying any equality $\delta^n X = \delta^n Y$ by $\delta^n$ yields $5^n X = 5^n Y$, and cancelling the nonzero integer $5^n$ proves that $\delta^n$ is cancellable in $R_5$ (`R5.mul_delta_pow_cancel`, invoked at `A400778/Conjectures.lean:1652`).

Let $a_0 = \alpha - 1$ (a unit in $R_5$ with inverse $a_0^{-1} = \alpha - 2$) and $c_0 = 2 - \alpha = \beta - 1$. Define diagonal blocks
$$a(j) = a_0, \quad b(j) = \begin{cases} 1 & j \text{ even}, \\ \alpha & j \text{ odd}, \end{cases} \quad c(j) = c_0, \quad d(j) = \begin{cases} 1 & j \text{ even}, \\ \beta & j \text{ odd}. \end{cases}$$
Set $P_5 = \begin{pmatrix} \mathrm{diag}(a) & \mathrm{diag}(b) \\ \mathrm{diag}(c) & \mathrm{diag}(d) \end{pmatrix}$ and $D_5 = \begin{pmatrix} T_\alpha & 0 \\ 0 & T_\beta \end{pmatrix}$, where $T_\lambda = T_n(4; u_\lambda, \ell_\lambda)$ has $u_\lambda(j) = -1$ ($j$ even) / $-\lambda$ ($j$ odd) and $\ell_\lambda(j) = -\lambda$ ($j$ even) / $-1$ ($j$ odd), so $u_\lambda(j)\ell_\lambda(j) = \lambda$.

1. Left-multiplying $P_5$ by $\begin{pmatrix} I_n & 0 \\ -c_0 a_0^{-1} I_n & I_n \end{pmatrix}$ ($\det = 1$) gives an upper block-triangular matrix whose diagonal entries satisfy $a(j) s(j) = a(j) d(j) - b(j) c(j) = -\delta$ for both parities of $j$. Hence $\det P_5 = (-\delta)^n$.
2. Direct entrywise arithmetic in $R_5$ verifies $P_5 L_O(5, k) = D_5 P_5$.

Taking determinants, multiplying both sides by $(-1)^n$ to convert $(-\delta)^n$ into $\delta^n$, and cancelling $\delta^n$ via `R5.mul_delta_pow_cancel` gives
$$\det L_O(5, k) = g_k(\alpha) g_k(\beta) \qquad \text{in } R_5.$$
Applying `tridiagSeq_hadamard_rec` with $p_1 = \alpha$, $p_2 = \beta$ ($s = \alpha + \beta = 3$, $q = \alpha\beta = 1$, $16s - 2q = 46$, $16q = 16$, $q^2 = 1$) and using injectivity of $\mathbb{Z} \hookrightarrow R_5$ (`R5.ofInt_injective`) gives for all $k \ge 5$:
$$\det L_O(5, k) = 16 \det L_O(5, k-1) - 46 \det L_O(5, k-2) + 16 \det L_O(5, k-3) - \det L_O(5, k-4).$$
Since $|E_{\mathrm{int}}(5, k)| = 2(k-1)$, $T(5, k) = 16^{k-1} \det L_O(5, k)$, and multiplying by $16^{k-1}$ gives for all $k \ge 5$:
$$T(5, k) = 256\,T(5, k-1) - 11776\,T(5, k-2) + 65536\,T(5, k-3) - 65536\,T(5, k-4). \qquad \square$$

---

### Conjecture 5 ($m = 6$)

For $m = 6$, let $n = k - 1$ and $c = \lfloor n / 2 \rfloor$. Partition $O_{\mathrm{int}}(6, k)$ (size $2n + c$) into Blocks 1 and 2 as for $m = 5$, plus Block 3 ($s \in \{0, \dots, c - 1\}$): $(5, 2s+2)$.

As in the $m = 4$ case, let $W \in \mathbb{Z}^{n \times c}$ be the even-column adjacency matrix (recording diagonal adjacency between the even-indexed vertices $(4, i+1)$ of Block 2 and the vertices $(5, 2s+2)$ of Block 3 with coefficient $-1$) and let $U \in \mathbb{Z}^{n \times c}$ be the odd-index selector matrix (selecting indices $i = 2s+1$, corresponding to even columns $C = 2s+2$):
$$W_{i, s} = \begin{cases} -1 & \text{if } i \in \{2s, 2s + 2\}, \\ 0 & \text{otherwise}, \end{cases} \qquad U_{i, s} = \begin{cases} 1 & \text{if } i = 2s + 1, \\ 0 & \text{otherwise}. \end{cases}$$
Then
$$L_O(6, k) = \begin{pmatrix} A & B & 0 \\ C & A & W \\ 0 & W^T & 4 I_c \end{pmatrix}.$$
Define diagonal matrices $D_2 = \mathrm{diag}(d_2)$ with $d_2(j) = 1$ ($j$ even) / $2$ ($j$ odd), and $D_{12} = \mathrm{diag}(d_{12})$ with $d_{12}(j) = -1$ ($j$ even) / $0$ ($j$ odd), and set
$$P_6 = \begin{pmatrix} I_n & D_2 & U \\ I_n & D_{12} & -U \\ U^T & -U^T & I_c \end{pmatrix}, \qquad D_6 = \begin{pmatrix} T_3 & 0 & 0 \\ 0 & A & 0 \\ 0 & 0 & 4 I_c \end{pmatrix},$$
where $T_3 = T_n(4; u_3, \ell_3)$ has $u_3(j) = -1$ ($j$ even) / $-3$ ($j$ odd) and $\ell_3(j) = -3$ ($j$ even) / $-1$ ($j$ odd), so $u_3(j)\ell_3(j) = 3$.

1. Using $U^T U = I_c$ and $U^T D_2 = 2 U^T$, two lower block-triangular row eliminations:
   $$E_1 = \begin{pmatrix} I_n & 0 & 0 \\ -I_n & I_n & 0 \\ -U^T & 0 & I_c \end{pmatrix}, \qquad E_2 = \begin{pmatrix} I_n & 0 & 0 \\ 0 & I_n & 0 \\ 0 & -3 U^T & 2 I_c \end{pmatrix}$$
   transform $P_6$ into the upper block-triangular matrix
   $$E_2 E_1 P_6 = \begin{pmatrix} I_n & D_2 & U \\ 0 & -2 I_n & -2 U \\ 0 & 0 & 6 I_c \end{pmatrix},$$
   whence $2^c \det P_6 = (-2)^n 6^c \ne 0$, so $\det P_6 \ne 0$.
2. Directly from the entrywise definitions of $W, U, A, B, C$, we have the elementary identities $U W^T = C$, $U^T A = 4 U^T + W^T$, $U^T B = 0$, $U^T C = W^T$, and $U^T W = 0$. Checking all nine blocks establishes $P_6 L_O(6, k) = D_6 P_6$.

Cancelling $\det P_6 \ne 0$ over $\mathbb{Z}$ gives
$$\det L_O(6, k) = 4^c \det T_3 \cdot \det A = 4^{\lfloor (k-1)/2 \rfloor} g_k(3) g_k(1).$$
Since $|E_{\mathrm{int}}(6, k)| + \lfloor (k-1)/2 \rfloor = \lfloor (5(k-1)+1)/2 \rfloor + \lfloor (k-1)/2 \rfloor = 3(k-1)$, we obtain
$$T(6, k) = 4^{3(k-1)} g_k(3) g_k(1) = 64^{k-1} g_k(3) g_k(1).$$
Applying `tridiagSeq_hadamard_rec` over $\mathbb{Z}$ with $p_1 = 3, p_2 = 1$ ($s = 4, q = 3, 16s - 2q = 58, 16q = 48, q^2 = 9$) and scaling by $64^{k-1}$ yields for all $k \ge 5$:
$$T(6, k) = 1024\,T(6, k-1) - 237568\,T(6, k-2) + 12582912\,T(6, k-3) - 150994944\,T(6, k-4). \qquad \square$$
