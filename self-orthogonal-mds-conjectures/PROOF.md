# Complete Classification for Conjecture 1 and Proof of Conjecture 2 for Extended GRS Codes, Odd Primes, and $q = 9$ (Shu Liu, arXiv:2611.30048v1)

**Reference paper:** Shu Liu, *"On Self-orthogonal MDS Codes"*, `arXiv:2611.30048v1` (Nov 23, 2026).

In `arXiv:2611.30048v1`, a $q$-ary $[n, k]$-linear code $\mathcal{C} \subseteq \mathbb{F}_q^n$ is **MDS** if $d(\mathcal{C}) = n - k + 1$ (equivalently, every $k \times k$ minor of a $k \times n$ generator matrix $G$ is nonzero), and **Euclidean self-orthogonal** if $\mathcal{C} \subseteq \mathcal{C}^\perp$ with respect to the Euclidean inner product $\langle \mathbf{u}, \mathbf{c} \rangle = \sum_{i=1}^n u_i c_i$ (equivalently, $G G^T = 0$, without field conjugation).

The paper poses two open nonexistence conjectures:
- **Conjecture 1:** *For an even $q \ge 4$, there do not exist $q$-ary $[q+2, 3]$ self-orthogonal MDS codes.*
- **Conjecture 2:** *For odd $q$, there do not exist any $[n, k] = [q+1, (q-1)/2]$ self-orthogonal MDS codes.*

---

## Summary of Main Results

1. **Conjecture 1 is FALSE for every even $q \ge 16$, and TRUE for $q \in \{4, 8\}$ (Complete Classification):**
   > **Theorem 1:** Let $q = 2^m \ge 4$. A $q$-ary $[q+2, 3]$ Euclidean self-orthogonal MDS code exists **if and only if** $q \ge 16$.

2. **Conjecture 2 is TRUE for every extended GRS code over every odd prime power $q \ge 3$, and UNCONDITIONALLY TRUE for every odd prime $q = p$ and for $q = 9$:**
   > **Theorem 2:**
   > - **(a) All odd prime powers (Extended GRS):** For every odd prime power $q \ge 3$, there does not exist a $q$-ary $[q+1, (q-1)/2]$ Euclidean self-orthogonal extended GRS code.
   > - **(b) Unconditional for all odd primes and $q = 9$:** Combined with Ball (2012, *J. Eur. Math. Soc.* 14(3), **Theorem 1.8**; projective form **Corollary 10.2**) for all odd primes $q = p \ge 5$, a direct elementary check at $q = 3$, and Segre (1955, *Ann. Mat. Pura Appl.* (4) 39, pp. 357–379) classifying $(q+1)$-arcs in $\mathrm{PG}(3, q)$ for odd $q$ (applied to $10$-arcs in $\mathrm{PG}(3, 9)$ for $k = 4$), Conjecture 2 holds unconditionally for **every odd prime $q = p$** and for **$q = 9$**.
   > - **(c) Remaining open scope:** For odd nonprime prime powers $q = p^h \ge 25$ ($h \ge 2$), Conjecture 2 holds for every extended GRS code and remains open solely for hypothetical non-GRS $[q+1, (q-1)/2]_q$ MDS codes (no such non-GRS codes are currently known in finite geometry; Glynn's $[10, 5]_9$ code has dimension $(q+1)/2$, not $(q-1)/2$).

---

## Part I: Complete Classification for Conjecture 1

Let $q = 2^m \ge 4$ be an even prime power. A $3 \times (q+2)$ matrix $G$ generates a $q$-ary $[q+2, 3]$ MDS code if and only if no three columns of $G$ are linearly dependent, i.e., the projective points $P_j = [\mathbf{g}_j] \in \mathrm{PG}(2, q)$ ($1 \le j \le q+2$) form a **hyperoval** $\mathcal{H} \subset \mathrm{PG}(2, q)$.

Fix projective representatives $\mathbf{p}_j = (x_j, y_j, z_j)^T$ of the points $P_j \in \mathcal{H}$. For a **fixed** generator matrix $G$ whose columns represent $\mathcal{H}$, we have $\mathbf{g}_j = u_j \mathbf{p}_j$ for unique nonzero scalars $u_j \in \mathbb{F}_q^*$, and $G G^T = 0$ is equivalent to
$$\sum_{j=1}^{q+2} u_j^2 \mathbf{p}_j \mathbf{p}_j^T = 0.$$
Conversely, since $\operatorname{char}(\mathbb{F}_q) = 2$, the Frobenius map $u \mapsto u^2$ is a bijection on $\mathbb{F}_q^*$; thus a hyperoval $\mathcal{H}$ admits **some** Euclidean self-orthogonal scaling $G$ (with columns $u_j \mathbf{p}_j$, $u_j \in \mathbb{F}_q^*$) if and only if there exist nonzero weights $(w_1, \dots, w_{q+2}) \in (\mathbb{F}_q^*)^{q+2}$ (giving $u_j = \sqrt{w_j}$) satisfying
$$\sum_{j=1}^{q+2} w_j \mathbf{p}_j \mathbf{p}_j^T = 0.$$

### 1.1 Separating-Quadratic Obstruction and Nonexistence for $q \in \{4, 8\}$

**Lemma 1.1 (Separating-Quadratic / Regular Hyperoval Obstruction).** *Let $F$ be any field of characteristic $2$, and let $G \in F^{3 \times n}$ satisfy $G G^T = 0$. Then for every homogeneous quadratic polynomial $Q(X, Y, Z) = a X^2 + b Y^2 + c Z^2 + d XY + e XZ + f YZ \in F[X, Y, Z]_2$,*
$$\sum_{j=1}^n Q(\mathbf{g}_j) = 0.$$
*In particular, if $\mathbf{g}_j = u_j \mathbf{p}_j$ ($u_j \in F^*$) and there exists a **separating quadratic** $Q$ vanishing at $n - 1$ of the representatives $\mathbf{p}_j$ and nonzero at the remaining representative $\mathbf{p}_{j_0}$, then $G G^T = 0$ is impossible. Consequently, no regular hyperoval $\mathcal{H} = \mathcal{K} \cup \{N\}$ (an irreducible conic $\mathcal{K}$ together with its nucleus $N$) in $\mathrm{PG}(2, q)$ can produce a Euclidean self-orthogonal $[q+2, 3]_q$ MDS code.*

*Proof.* Expanding by linearity,
$$\sum_{j=1}^n Q(\mathbf{g}_j) = a (GG^T)_{11} + b (GG^T)_{22} + c (GG^T)_{33} + d (GG^T)_{12} + e (GG^T)_{13} + f (GG^T)_{23} = 0.$$
If $\mathbf{g}_j = u_j \mathbf{p}_j$ with $u_j \in F^*$ and $Q(\mathbf{p}_j) = 0$ for all $j \neq j_0$ while $Q(\mathbf{p}_{j_0}) \neq 0$, then homogeneity of degree $2$ gives
$$0 = \sum_{j=1}^n Q(u_j \mathbf{p}_j) = \sum_{j=1}^n u_j^2 Q(\mathbf{p}_j) = u_{j_0}^2 Q(\mathbf{p}_{j_0}),$$
contradicting $u_{j_0} \neq 0$ and $Q(\mathbf{p}_{j_0}) \neq 0$. $\square$

**Lemma 1.2 (Projective Frame Normalization).** *Let $G \in \mathbb{F}_q^{3 \times (q+2)}$ ($q$ even) generate a $[q+2, 3]_q$ MDS code. Then there exist an invertible matrix $A \in \mathrm{GL}_3(\mathbb{F}_q)$, a column permutation $\pi \in S_{q+2}$, nonzero scalars $u_1, \dots, u_{q+2} \in \mathbb{F}_q^*$, and a bijection $f : \mathbb{F}_q \to \mathbb{F}_q$ with $f(0) = 0$ and $f(1) = 1$ such that the permuted and row-transformed matrix $G' = A G P_\pi$ has columns*
- *$u_t (1, t, f(t))^T$ for $t \in \mathbb{F}_q$,*
- *$u_\infty (0, 1, 0)^T$ and $u_N (0, 0, 1)^T$.*

*Moreover, $G' (G')^T = A (G P_\pi P_\pi^T G^T) A^T = A (G G^T) A^T$, so $G G^T = 0 \iff G' (G')^T = 0$ (retaining the original nonzero column scales $u_j$ as multipliers in the Gram sum).*

*Proof.* Let $\mathbf{g}_1, \dots, \mathbf{g}_{q+2}$ be the columns of $G$. Since every three columns are linearly independent, pick any four columns; the first three form a basis of $\mathbb{F}_q^3$, and expressing the fourth in this basis yields all three coordinates nonzero (otherwise three of the four columns would be linearly dependent). Thus there exists $A \in \mathrm{GL}_3(\mathbb{F}_q)$ mapping the first three chosen projective points to $[1:0:0], [0:1:0], [0:0:1]$ and the fourth to $[1:1:1]$.

Now consider the $q+2$ transformed columns $A \mathbf{g}_j$. The line $X = 0$ in $\mathrm{PG}(2, q)$ already contains the two points $[0:1:0]$ and $[0:0:1]$; since no three points of the hyperoval are collinear, no other column can have first coordinate $0$. Rescaling each remaining column by the inverse of its nonzero first coordinate (while retaining that first coordinate as the nonzero column multiplier $u_j$), the remaining $q$ columns have projective representatives $(1, y_j, z_j)^T$ (including $(1, 0, 0)^T$ and $(1, 1, 1)^T$).
- Every line through $[0:0:1]$ has the form $Y = t X$ ($t \in \mathbb{F}_q$) or $X = 0$. Since $[0:0:1]$ is on the hyperoval and no line meets a hyperoval in more than $2$ points, each line $Y = t X$ contains at most one of the $q$ affine points $(1, y_j, z_j)^T$. Hence the $q$ values $y_j \in \mathbb{F}_q$ are pairwise distinct, so $y_j$ ranges bijectively over $\mathbb{F}_q$. Permuting the affine columns so that $y_t = t$ writes the $q$ affine representatives as $(1, t, f(t))^T$ for a function $f : \mathbb{F}_q \to \mathbb{F}_q$.
- Symmetrically, each line $Z = s X$ through $[0:1:0]$ contains at most one affine point, so $f : \mathbb{F}_q \to \mathbb{F}_q$ is injective, hence bijective.
- Because $[1:0:0]$ and $[1:1:1]$ are among the affine points, $f(0) = 0$ and $f(1) = 1$.

Finally, permuting columns preserves $G G^T$ (since $P_\pi P_\pi^T = I_{q+2}$), and left-multiplying by invertible $A \in \mathrm{GL}_3(\mathbb{F}_q)$ transforms $G G^T \mapsto A (G G^T) A^T$, which vanishes if and only if $G G^T = 0$. $\square$

**Theorem 1.3 ($q = 4$ and $q = 8$).** *There do not exist $q$-ary $[q+2, 3]$ Euclidean self-orthogonal MDS codes for $q = 4$ or $q = 8$.*

*Proof.* By Lemma 1.2, any $[q+2, 3]_q$ Euclidean self-orthogonal MDS generator matrix $G$ transforms (preserving $G G^T = 0$ and retaining nonzero column multipliers $u_j$) to a scaled normalized hyperoval $\{(1, t, f(t)) : t \in \mathbb{F}_q\} \cup \{(0,1,0), (0,0,1)\}$ with $f : \mathbb{F}_q \to \mathbb{F}_q$ bijective and $f(0) = 0, f(1) = 1$. Exhaustive enumeration of all $(q - 2)!$ such bijections (independently checked in `scripts/verify.py` and in kernel-checked Lean 4 `q4_all_normalized_hyperovals_regular`, `q8_all_normalized_hyperovals_regular`) establishes:
- For $q = 4$ ($2! = 2$ bijections): exactly $1$ bijection yields a hyperoval ($f = [0, 1, 3, 2]$), and the quadratic $Q(X,Y,Z) = X^2 + YZ$ vanishes on $5$ of its $6$ points and is nonzero at $(1, 0, 0)$.
- For $q = 8$ ($6! = 720$ bijections): exactly $10$ bijections yield hyperovals, and each of the $10$ admits an explicit separating quadratic $Q$ vanishing on $9$ of its $10$ points and nonzero at the remaining point. (By Segre 1957, every hyperoval in $\mathrm{PG}(2, 4)$ and $\mathrm{PG}(2, 8)$ is in fact regular; however, Lemma 1.1 requires only the existence of a separating quadratic vanishing on all but one point, without needing to establish nonsingularity or geometric nucleus classification.)

Applying Lemma 1.1 to the separating quadratic $Q$ rules out $G' (G')^T = 0$, hence $G G^T = 0$. $\square$

---

### 1.2 Minimal Counterexample at $q = 16$ ($[18, 3]_{16}$)

**Theorem 1.4 ($q = 16$).** *There exists a $16$-ary $[18, 3]$ Euclidean self-orthogonal MDS code.*

*Construction.* Represent $\mathbb{F}_{16} = \mathbb{F}_2[\alpha]/(\alpha^4 + \alpha + 1)$ by integers $0, \dots, 15$ via binary expansion $b_0 + b_1 \alpha + b_2 \alpha^2 + b_3 \alpha^3 \leftrightarrow \sum b_i 2^i$. Take the irregular Lunelli–Sce / Subiaco hyperoval with parameter $d = \alpha = 2$:
$$f_{16}(t) = \frac{d^2(t^4 + t) + d^2(1 + d + d^2)(t^3 + t^2)}{t^4 + d^2 t^2 + 1} + t^{1/2},$$
whose values for $t = 0, 1, \dots, 15$ are:
$$f_{16} = [0, 1, 9, 6, 7, 4, 14, 12, 11, 13, 15, 10, 8, 5, 2, 3].$$
Set $\mathbf{p}_t = (1, t, f_{16}(t))^T$ for $t \in \mathbb{F}_{16}$, $\mathbf{p}_{16} = (0, 1, 0)^T$, $\mathbf{p}_{17} = (0, 0, 1)^T$, and choose column multipliers:
$$\mathbf{u}_{16} = [4, 2, 9, 6, 13, 1, 1, 10, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1] \in (\mathbb{F}_{16}^*)^{18}$$
(so $\mathbf{w}_{16} = \mathbf{u}_{16}^2 = [3, 4, 13, 7, 14, 1, 1, 8, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1]$). Let $G_{16} \in \mathbb{F}_{16}^{3 \times 18}$ have $j$-th column $u_{16, j} \mathbf{p}_j$. Then:
1. $G_{16} G_{16}^T = 0$ over $\mathbb{F}_{16}$.
2. All $\binom{18}{3} = 816$ maximal $3 \times 3$ minors of $G_{16}$ are nonzero.

Both properties are certified directly by the Lean 4 kernel (`conj1_disproof_q16` in `lean/Conj1_Complete.lean`) and independently in `scripts/verify.py`. $\square$

---

### 1.3 Counterexample at $q = 64$ ($[66, 3]_{64}$, Exception $m = 6$ to the Translation-Family Construction)

**Theorem 1.5 ($q = 64$).** *There exists a $64$-ary $[66, 3]$ Euclidean self-orthogonal MDS code.*

*Construction.* Represent $\mathbb{F}_{64} = \mathbb{F}_2[\alpha]/(\alpha^6 + \alpha + 1)$ by integers $0, \dots, 63$. Take the Subiaco hyperoval with parameter $d = \alpha = 2$, giving $f_{64}(0), \dots, f_{64}(63)$:
```
[0, 1, 20, 44, 57, 15, 7, 12, 52, 48, 28, 43, 51, 59, 9, 56,
 61, 6, 58, 4, 27, 18, 32, 34, 36, 35, 17, 14, 19, 47, 38, 30,
 42, 10, 21, 45, 11, 29, 31, 26, 22, 55, 62, 3, 25, 49, 53, 60,
 16, 63, 54, 24, 40, 33, 50, 8, 2, 39, 23, 5, 41, 46, 37, 13]
```
with columns $\mathbf{p}_t = (1, t, f_{64}(t))^T$ ($t \in \mathbb{F}_{64}$), $\mathbf{p}_{64} = (0, 1, 0)^T$, $\mathbf{p}_{65} = (0, 0, 1)^T$, and column multipliers
$$\mathbf{u}_{64} = [40, 26, 46, 38, 59, \underbrace{1, 1, \dots, 1}_{61 \text{ ones}}] \in (\mathbb{F}_{64}^*)^{66}.$$
Then $G_{64} G_{64}^T = 0$ and all $\binom{66}{3} = 45{,}760$ maximal $3 \times 3$ minors of $G_{64}$ are nonzero. Both are certified in Lean 4 (`conj1_disproof_q64` in `lean/Conj1_Complete.lean`, via the formal slope-surjectivity-to-determinant proof `G64_mds`) and directly enumerated over all $45{,}760$ triples in `scripts/verify.py`. $\square$

---

### 1.4 Closed-Form Infinite Family for All $q = 2^m$ with $m \ge 5, m \neq 6$

**Lemma 1.6 (Coprime Exponent).** *For every integer $m \ge 5$ with $m \neq 6$, there exists an integer $k$ with $2 \le k \le m - 2$ and $\gcd(k, m) = 1$.*

*Proof.* Set
$$k := \begin{cases} 2 & \text{if } m \text{ is odd } (m \ge 5), \\ 2s - 1 & \text{if } m = 4s \text{ with } s \ge 2, \\ 2s - 1 & \text{if } m = 4s + 2 \text{ with } s \ge 2. \end{cases}$$
In all three cases $2 \le k \le m - 2$. Moreover:
- if $m$ is odd, $\gcd(2, m) = 1$;
- if $m = 4s = 2(2s - 1) + 2$, $\gcd(2s - 1, 4s) = \gcd(2s - 1, 2) = 1$;
- if $m = 4s + 2 = 2(2s - 1) + 4$, $\gcd(2s - 1, 4s + 2) = \gcd(2s - 1, 4) = 1$. $\square$

**Theorem 1.7 (Infinite Family for All $q = 2^m$, $m \ge 5$, $m \neq 6$).** *Let $q = 2^m$ with $m \ge 5$ and $m \neq 6$. Choose $k$ as in Lemma 1.6 ($2 \le k \le m - 2$, $\gcd(k, m) = 1$), put $r = 2^k$, and choose $\beta \in \mathbb{F}_q$ with $\operatorname{Tr}_{\mathbb{F}_q / \mathbb{F}_2}(\beta) = 1$ (such $\beta$ always exists because the trace polynomial $\operatorname{Tr}_{\mathbb{F}_q / \mathbb{F}_2}(x) = \sum_{i=0}^{m-1} x^{2^i}$ is nonzero of degree $2^{m-1} < 2^m = |\mathbb{F}_q|$, hence does not vanish identically on $\mathbb{F}_q$, and satisfies $\operatorname{Tr}(x)^2 + \operatorname{Tr}(x) = x^{2^m} + x = 0$, so its image lies in $\mathbb{F}_2 = \{0, 1\}$ and must include $1$). Define $w : \mathbb{F}_q \to \mathbb{F}_q$ by*
$$w(0) = \beta, \qquad w(t) = t^{-2r} + t^{-2} + \beta \quad (t \in \mathbb{F}_q^*),$$
*and let $u(t) = \sqrt{w(t)} = w(t)^{2^{m-1}}$. Let $G \in \mathbb{F}_q^{3 \times (q+2)}$ have columns:*
- *$u(t)\,(1, t, t^r)^T$ for $t \in \mathbb{F}_q$,*
- *$(0, 1, 0)^T$ and $(0, 0, 1)^T$.*

*Then $G$ generates a $q$-ary $[q+2, 3]$ Euclidean self-orthogonal MDS code.*

*Proof.*
1. **All multipliers are nonzero ($u(t) \neq 0$):**
   Since $\operatorname{Tr}_{\mathbb{F}_q / \mathbb{F}_2}(\beta) = 1$, we have $\beta \neq 0$, so $w(0) = \beta \neq 0$. For $t \in \mathbb{F}_q^*$, put $v = t^{-2} \in \mathbb{F}_q^*$. Because $r = 2^k$, $\operatorname{Tr}(v^r) = \operatorname{Tr}(v^{2^k}) = \operatorname{Tr}(v)$, and therefore
   $$\operatorname{Tr}(w(t)) = \operatorname{Tr}(v^r + v + \beta) = \operatorname{Tr}(v) + \operatorname{Tr}(v) + \operatorname{Tr}(\beta) = 0 + 1 = 1 \neq 0.$$
   Hence $w(t) \neq 0$ and $u(t) = \sqrt{w(t)} \neq 0$ for every $t \in \mathbb{F}_q$.

2. **MDS property (all $\binom{q+2}{3}$ maximal minors are nonzero):**
   Since all $u(t) \neq 0$, scaling columns multiplies each $3 \times 3$ minor by a nonzero scalar, so it suffices to check the unscaled points $\mathcal{H} = \{(1, t, t^r) : t \in \mathbb{F}_q\} \cup \{(0, 1, 0), (0, 0, 1)\}$ (a translation hyperoval):
   - *Three affine points* $(1, t_1, t_1^r), (1, t_2, t_2^r), (1, t_3, t_3^r)$ (distinct $t_1, t_2, t_3$): set $a = t_2 + t_1 \neq 0$ and $b = t_3 + t_1 \neq 0$ ($a \neq b$). Since $x \mapsto x^r$ is additive in characteristic $2$,
     $$\det \begin{pmatrix} 1 & 1 & 1 \\ t_1 & t_2 & t_3 \\ t_1^r & t_2^r & t_3^r \end{pmatrix} = a b^r + b a^r = a b \left(b^{r-1} + a^{r-1}\right).$$
     This vanishes iff $(a b^{-1})^{r-1} = 1$. Since $\gcd(r - 1, q - 1) = \gcd(2^k - 1, 2^m - 1) = 2^{\gcd(k, m)} - 1 = 1$, we have $(a b^{-1})^{r-1} = 1 \implies a b^{-1} = 1 \implies a = b$, contradiction.
   - *Two affine points + $(0, 1, 0)$:* $\det = t_2^r + t_1^r = (t_2 + t_1)^r \neq 0$.
   - *Two affine points + $(0, 0, 1)$:* $\det = t_2 + t_1 \neq 0$.
   - *One affine point + $(0, 1, 0)$ + $(0, 0, 1)$:* $\det = 1 \neq 0$.

3. **Euclidean self-orthogonality ($G G^T = 0$):**
   Note $4 \le r = 2^k \le 2^{m-2} = q/4$, so $2r \le q/2 \le q - 4$ (as $q \ge 32$). For every $t \in \mathbb{F}_q$ (including $t = 0$, since $q - 1 - 2r > 0$ and $q - 3 > 0$),
   $$w(t) = t^{q - 1 - 2r} + t^{q - 3} + \beta.$$
   Recall the elementary finite-field power sum: for $0 < e < 2(q - 1)$, $\sum_{t \in \mathbb{F}_q} t^e = 1$ if $e = q - 1$ and $0$ otherwise, while $\sum_{t \in \mathbb{F}_q} 1 = 0$. Therefore, for any $s \in \{0, 1, 2, r, r+1, 2r\}$:
   $$\sum_{t \in \mathbb{F}_q} w(t) t^s = \sum_{t \in \mathbb{F}_q} t^{q - 1 - 2r + s} + \sum_{t \in \mathbb{F}_q} t^{q - 3 + s} + \beta \sum_{t \in \mathbb{F}_q} t^s.$$
   Inspecting the three exponents for each $s \le 2r \le q - 4$:
   - $0 < q - 1 - 2r + s \le q - 1$, equal to $q - 1$ iff $s = 2r$;
   - $0 < q - 3 + s \le q - 3 + 2r < 2(q - 1)$, equal to $q - 1$ iff $s = 2$;
   - $0 \le s \le 2r < q - 1$, so $\sum_{t \in \mathbb{F}_q} t^s = 0$ always.
   Since $2r \ge 8 > 2$, we obtain
   $$\sum_{t \in \mathbb{F}_q} w(t) t^s = \begin{cases} 1 & \text{if } s \in \{2, 2r\}, \\ 0 & \text{if } s \in \{0, 1, r, r+1\}. \end{cases}$$
   Adding the two infinite columns $(0, 1, 0)^T$ and $(0, 0, 1)^T$ contributes $1$ to $(G G^T)_{22}$ ($s = 2$) and $1$ to $(G G^T)_{33}$ ($s = 2r$), and $0$ to all other entries. Hence in characteristic $2$:
   $$(G G^T)_{11} = (G G^T)_{12} = (G G^T)_{13} = (G G^T)_{23} = 0, \quad (G G^T)_{22} = 1 + 1 = 0, \quad (G G^T)_{33} = 1 + 1 = 0.$$
   Thus $G G^T = 0$. $\square$

Combining Theorems 1.3 ($q = 4, 8$), 1.4 ($q = 16$), 1.5 ($q = 64$), and 1.7 ($q = 2^m$ for all $m \ge 5, m \neq 6$) proves **Theorem 1** for **every even prime power $q = 2^m \ge 4$**.

---

## Part II: Proof of Conjecture 2 for Extended GRS Codes, Odd Primes, and $q = 9$

Let $q \ge 3$ be any odd prime power and $k = (q - 1)/2$.

### 2.1 Nonexistence of Extended GRS $[q+1, (q-1)/2]_q$ Self-Orthogonal Codes

Up to row operations ($\mathrm{GL}_k(\mathbb{F}_q)$, which leave the code invariant) and coordinate permutations (which preserve both MDS and Euclidean self-orthogonality), every $q$-ary $[q+1, k]$ extended GRS code (equivalently, every MDS code whose projective columns lie on a normal rational curve in $\mathrm{PG}(k-1, q)$, **retaining the original nonzero column multipliers** because arbitrary coordinate scaling does *not* preserve Euclidean self-orthogonality) has a generator matrix $G$ whose $q+1$ columns are:
- $v_\alpha (1, \alpha, \alpha^2, \dots, \alpha^{k-1})^T$ for $\alpha \in \mathbb{F}_q$, and
- $v_\infty (0, 0, \dots, 0, 1)^T$ for $\infty$,

where $v_\alpha, v_\infty \in \mathbb{F}_q^*$. Euclidean self-orthogonality $G G^T = 0$ requires $(G G^T)_{i, j} = 0$ for all $0 \le i, j \le k - 1$. Putting $s = i + j \in \{0, 1, \dots, 2k - 2\} = \{0, 1, \dots, q - 3\}$ and $w_\alpha = v_\alpha^2 \in (\mathbb{F}_q^*)^2$, $w_\infty = v_\infty^2 \in (\mathbb{F}_q^*)^2$:
- For every $0 \le s < q - 3$ (empty when $q = 3$, since $q - 3 = 0$), we can pick $0 \le i, j \le k - 1$ with $i + j = s$ and $j < k - 1$ (e.g., $(i, j) = (s, 0)$ if $s < k$, or $(i, j) = (k - 1, s - (k - 1))$ if $k \le s < 2k - 2$), so the $\infty$-entry vanishes and $(G G^T)_{i, j} = 0$ gives $\sum_{\alpha \in \mathbb{F}_q} w_\alpha \alpha^s = 0$.
- For $i = j = k - 1$, $i + j = 2k - 2 = q - 3$ and $(G G^T)_{k-1, k-1} = 0$ gives $\sum_{\alpha \in \mathbb{F}_q} w_\alpha \alpha^{q-3} + w_\infty = 0$.

Thus $G G^T = 0$ implies the moment system:
$$\sum_{\alpha \in \mathbb{F}_q} w_\alpha \alpha^s = 0 \quad (0 \le s < q - 3), \qquad \sum_{\alpha \in \mathbb{F}_q} w_\alpha \alpha^{q-3} + w_\infty = 0. \tag{$\star$}$$

**Lemma 2.1 (Kronecker Delta Telescoping Identity).** *For every finite field $\mathbb{F}_q$ ($q \ge 3$) and all $x, \alpha \in \mathbb{F}_q$ (with $0^0 = 1$),*
$$1 - \sum_{j=0}^{q-1} x^{q-1-j} \alpha^j = \delta_{x, \alpha} = \begin{cases} 1 & \text{if } x = \alpha, \\ 0 & \text{if } x \neq \alpha. \end{cases}$$

*Proof.*
- If $x \neq \alpha$: multiplying the geometric sum by $x - \alpha \neq 0$ telescopes to
  $$(x - \alpha) \sum_{j=0}^{q-1} x^{q-1-j} \alpha^j = x^q - \alpha^q = x - \alpha,$$
  using $a^q = a$ on $\mathbb{F}_q$. Cancelling $x - \alpha \neq 0$ gives $\sum_{j=0}^{q-1} x^{q-1-j} \alpha^j = 1$, hence $1 - 1 = 0$.
- If $x = \alpha = 0$: for every $0 \le j \le q - 1$, at least one of $q - 1 - j$ and $j$ is positive (since $q \ge 3$), so every term is $0$, giving $1 - 0 = 1$.
- If $x = \alpha \neq 0$: each term equals $x^{q-1}$, so the sum equals $q \cdot x^{q-1} = 0$ (since $\operatorname{char}(\mathbb{F}_q) \mid q$), giving $1 - 0 = 1$. $\square$

**Theorem 2.1.** *For every odd prime power $q \ge 3$, there does not exist a $q$-ary $[q+1, (q-1)/2]$ Euclidean self-orthogonal extended GRS code.*

*Proof.* Suppose $(\star)$ holds with $w_\alpha = v_\alpha^2 \in (\mathbb{F}_q^*)^2$ and $w_\infty = v_\infty^2 \in (\mathbb{F}_q^*)^2$. Put $S_j := \sum_{\alpha \in \mathbb{F}_q} w_\alpha \alpha^j$. By Lemma 2.1, for every $x \in \mathbb{F}_q$,
$$w_x = \sum_{\alpha \in \mathbb{F}_q} w_\alpha \delta_{x, \alpha} = \sum_{\alpha \in \mathbb{F}_q} w_\alpha - \sum_{j=0}^{q-1} x^{q-1-j} S_j.$$
By $(\star)$, $S_j = 0$ for all $0 \le j < q - 3$, and $S_{q-3} = -w_\infty$. Only the three terms $j = q - 3, q - 2, q - 1$ survive (this holds uniformly even at $q = 3$, where $q - 3 = 0$ and the low-moment range $0 \le j < 0$ is empty):
$$w_x = w_\infty x^2 + c_1 x + c_0 \qquad (\forall x \in \mathbb{F}_q),$$
where $c_1 = -S_{q-2}$ and $c_0 = \sum_{\alpha \in \mathbb{F}_q} w_\alpha - S_{q-1}$.

Since $q$ is odd ($2 \neq 0$ in $\mathbb{F}_q$) and $w_\infty = v_\infty^2 \neq 0$, we complete the square: put $h := c_1 / (2 w_\infty)$ and $d := c_0 / w_\infty - h^2$. Then for every $y \in \mathbb{F}_q$, setting $x = y - h$ yields
$$y^2 + d = \frac{w_x}{w_\infty} = \left(\frac{v_x}{v_\infty}\right)^2 \in (\mathbb{F}_q^*)^2.$$
Let $S_{\mathrm{nz}} = \{z^2 : z \in \mathbb{F}_q^*\}$ be the set of nonzero squares in $\mathbb{F}_q$. Since $0 \notin S_{\mathrm{nz}}$, the set of all squares $S_{\mathrm{all}} = \{0\} \cup S_{\mathrm{nz}}$ has cardinality $|S_{\mathrm{nz}}| + 1$. Because the translation $t \mapsto t + d$ is injective on $\mathbb{F}_q$, the set $\{t + d : t \in S_{\mathrm{all}}\} = \{y^2 + d : y \in \mathbb{F}_q\}$ also has cardinality $|S_{\mathrm{nz}}| + 1$, yet is contained in $S_{\mathrm{nz}}$ of cardinality $|S_{\mathrm{nz}}|$, a contradiction. $\square$

### 2.2 Unconditional Corollaries for Odd Primes and $q = 9$

**Corollary 2.2.** *Conjecture 2 holds unconditionally for:*
1. **$q = 3$ (direct elementary argument, bypassing projective classification):** Any $[4, 1]_3$ MDS code is generated by a single vector $(a_1, a_2, a_3, a_4) \in (\mathbb{F}_3^*)^4$; since $a_i^2 = 1$ in $\mathbb{F}_3$, $\sum_{i=1}^4 a_i^2 = 4 \equiv 1 \neq 0 \pmod 3$.
2. **Every odd prime $q = p \ge 5$:** By S. Ball, *"On sets of vectors of a finite vector space in which every subset of basis size is a basis"*, *J. Eur. Math. Soc.* **14**(3) (2012), 733–748, **Theorem 1.8** (projective form **Corollary 10.2**), every $(p+1)$-arc in $\mathrm{PG}(k-1, p)$ with $k \le p$ is a normal rational curve. Since $(p - 1)/2 < p$, after applying $\mathrm{GL}_k(\mathbb{F}_p)$ row operations and coordinate permutations (both preserving Euclidean self-orthogonality) while **retaining the original nonzero column multipliers**, every $[p+1, (p-1)/2]_p$ MDS generator matrix takes the extended GRS form above; Theorem 2.1 then rules out $G G^T = 0$.
3. **$q = 9$ ($[10, 4]_9$):** Here $k = 4$, so the columns form a $10$-arc in $\mathrm{PG}(3, 9)$. By B. Segre, *"Curve razionali normali e $k$-archi negli spazi finiti"*, *Ann. Mat. Pura Appl.* (4) **39** (1955), 357–379, every $(q+1)$-arc in $\mathrm{PG}(3, q)$ for odd $q$ is a twisted cubic (normal rational curve in $\mathrm{PG}(3, q)$). Retaining the nonzero column multipliers, every $[10, 4]_9$ MDS generator matrix takes the extended GRS form above, and Theorem 2.1 rules out $G G^T = 0$.

---

## Part III: Scope of the Machine-Checked Lean 4 Formalization

The Lean 4 files (`leanprover/lean4:v4.36.0`, zero Mathlib, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`, standard axioms `[propext, Classical.choice, Quot.sound]` only) provide a **verified formalization of the key algebraic components and concrete disproofs** (not a full end-to-end machine-checked iff classification). Specifically:

### What `lean/Conj1_Complete.lean` proves directly in Lean 4
- **Concrete disproofs (`conj1_disproof_q16`, `conj1_disproof_q64`):** Unconditional existence of $16$-ary $[18, 3]$ and $64$-ary $[66, 3]$ Euclidean self-orthogonal MDS codes — verifying nonzero multipliers, $G G^T = 0$, and the MDS property (all $816$ minors directly at $q = 16$; formal slope-surjectivity-to-determinant proof `G64_mds` at $q = 64$, complemented by direct enumeration of all $45{,}760$ minors in `scripts/verify.py`).
- **General separating-quadratic obstruction (`regular_hyperoval_not_self_orthogonal`):** Proved unconditionally over any characteristic-$2$ field.
- **Conditional infinite-family algebra (`exists_coprime_exp`, `thCol_mds`, `thCol_self_orthogonal`):** Proves Lemma 1.6 unconditionally for all $m \ge 5, m \neq 6$, and proves both the MDS property and $G G^T = 0$ for the translation-hyperoval construction given any `TranslationHyperovalField` instance. (Constructing `TranslationHyperovalField` instances for all eligible $m$ from finite-field theory is given in Section 1.4 above, not formalized in Lean.)
- **Finite separating-quadratic certificates for $q = 4, 8$ (`q4_all_normalized_hyperovals_regular`, `q8_all_normalized_hyperovals_regular`):** Closed kernel computations verifying that every hyperoval among the enumerated $2! = 2$ (for $q = 4$) and $6! = 720$ (for $q = 8$) normalized bijections admits a separating quadratic. (The frame-normalization Lemma 1.2 from arbitrary $[q+2, 3]_q$ MDS matrices, list exhaustiveness of the permutation generator, slope-to-determinant equivalence at $q = 8$, and linking the Boolean checker to `regular_hyperoval_not_self_orthogonal` are carried out in Section 1.1 above, not formalized in Lean.)

### What `lean/Conj2_ExtendedGRS.lean` proves directly in Lean 4
- **Matrix-to-moment bridge and full extended GRS nonexistence (`extendedGRSMatrixSO_to_moments`, `kronecker_delta_identity`, `no_self_orthogonal_extended_grs_matrix`):** Proved unconditionally for any `OddFiniteField` of odd order $q \ge 3$ directly from the $[q+1, (q-1)/2]_q$ extended GRS matrix predicate $G G^T = 0$ (using the corrected low-moment range `s < qOrder F - 3`, which is vacuous at $q = 3$).
- **Concrete field instantiations (`no_extended_grs_F3`, `no_extended_grs_F7`, `no_extended_grs_F9` + `q3_orth_low_vacuous`, `q3_matrix_single_gram_eq`):** Realizes `OddFiniteField` on $\mathbb{F}_3$ (regression test for the $q = 3, k = 1$ boundary case), $\mathbb{F}_7$, and $\mathbb{F}_9$. (The external arc classifications of Ball 2012 and Segre 1955 transporting arbitrary MDS codes to extended GRS form are cited in Section 2.2 above, not formalized in Lean.)
