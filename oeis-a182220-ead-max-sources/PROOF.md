# Complete Proof of OEIS A182220 and the Row Support of OEIS A182162

## 1. Problem Statement and Definitions

Let $n \ge 1$ be a positive integer.

- A **simple directed graph** (digraph) on $n$ labeled vertices is a pair $G = (V, E)$ with $|V| = n$ (without loss of generality, $V = \{0, 1, \dots, n-1\}$) and $E \subseteq V \times V$ containing no self-loops ($(u, u) \notin E$ for all $u \in V$).
- For each vertex $u \in V$, its **out-neighborhood** is
  $$N^+(u) = \{v \in V : (u, v) \in E\}.$$
- $G$ is **acyclic** (a DAG) if it contains no directed cycle of length $\ge 1$, i.e., there is no sequence of vertices $v_0, v_1, \dots, v_t$ ($t \ge 1$) with $v_t = v_0$ and $(v_i, v_{i+1}) \in E$ for all $0 \le i < t$.
- $G$ is **extensional** if distinct vertices have distinct out-neighborhoods:
  $$\forall u, v \in V, \quad u \neq v \implies N^+(u) \neq N^+(v).$$
- An **extensional acyclic digraph (EAD)** is a digraph that is both acyclic and extensional. (Equivalently, via the Mostowski collapse, unlabeled EADs correspond bijectively to finite transitive sets of hereditarily finite sets; see Policriti & Tomescu 2011 and Wagner 2012/2013.)
- A vertex $v \in V$ is a **source** if its in-degree is $0$, i.e., there is no $u \in V$ such that $(u, v) \in E$. Denote the set of sources of $G$ by $S(G)$ and its cardinality by $s(G) = |S(G)|$.

**OEIS A182162** is the irregular triangle $T(n, k)$ counting the number of labeled EADs on $n$ vertices with exactly $k$ sources ($k \ge 1$).  
**OEIS A182220** is the sequence $a(n)$ ($n \ge 1$) defined as the largest integer $k$ such that there exists an EAD on $n$ labeled vertices with $k$ sources (equivalently, the length of row $n$ of A182162, provided there are no gaps in the row support).

Define for $n \ge 1$:
$$a^*(n) = \begin{cases} 1, & n = 1, \\ n - 1 - \lfloor \log_2(n - 1) \rfloor = n - \lceil \log_2 n \rceil, & n \ge 2. \end{cases}$$

---

## 2. Main Theorem

> **Theorem 1 (Complete Characterization of Realizable Source Counts / Row Support of A182162).**
> For every integer $n \ge 1$ and every $k \in \mathbb{N}$, there exists an extensional acyclic digraph on $n$ labeled vertices with exactly $k$ sources **if and only if**
> $$1 \le k \le a^*(n).$$

> **Corollary 2 (Resolution of OEIS A182220).**
> For every $n \ge 1$, the maximum number of sources in an EAD on $n$ labeled vertices is
> $$a(n) = a^*(n) = \begin{cases} 1, & n = 1, \\ n - 1 - \lfloor \log_2(n - 1) \rfloor = n - \lceil \log_2 n \rceil, & n \ge 2. \end{cases}$$
> Moreover, for every $n \ge 1$, the support of row $n$ of OEIS A182162 is the contiguous interval $\{1, 2, \dots, a(n)\}$, so the row length of A182162 equals $a(n)$.

---

## 3. Proof of Theorem 1

### 3.1 Necessity of $1 \le k$ (Acyclicity)

**Lemma 1.** Every acyclic digraph $G = (V, E)$ on $n \ge 1$ vertices has at least one source: $s(G) \ge 1$.

*Proof.* Suppose for contradiction that $s(G) = 0$. Then every vertex $v \in V$ has at least one incoming edge, so we may choose a predecessor function $p : V \to V$ with $(p(v), v) \in E$ for all $v \in V$. Fix any $v_0 \in V$ and define $w_0 = v_0$, $w_{t+1} = p(w_t)$ for $t \ge 0$. By the pigeonhole principle applied to $w_0, w_1, \dots, w_n \in V$ ($n + 1$ elements in a set of size $n$), there exist indices $0 \le i < j \le n$ with $w_i = w_j$. Then
$$w_j \to w_{j-1} \to \dots \to w_i = w_j$$
is a directed cycle of length $j - i \ge 1$ in $G$, contradicting acyclicity. $\square$

### 3.2 Necessity of $k \le a^*(n)$ (Extensionality)

**Lemma 2.** Every extensional digraph $G = (V, E)$ on $n \ge 1$ vertices satisfies
$$n \le 2^{n - s(G)}.$$
Consequently, $s(G) \le a^*(n)$. (Note that acyclicity is not even required for this upper bound.)

*Proof.* Let $S = S(G)$ be the set of sources of $G$ ($|S| = s(G)$), and let $R = V \setminus S$ be the set of non-sources ($|R| = n - s(G)$).

For every vertex $u \in V$ and every $v \in N^+(u)$, the directed edge $(u, v) \in E$ witnesses that $v$ has in-degree at least $1$, so $v \notin S$, i.e., $v \in R$. Therefore,
$$N^+(u) \subseteq R \quad \text{for all } u \in V.$$
Hence $u \mapsto N^+(u)$ is a map from $V$ into the power set $\mathcal{P}(R)$. By extensionality, this map is injective. Comparing cardinalities yields
$$n = |V| \le |\mathcal{P}(R)| = 2^{|R|} = 2^{n - s(G)}.$$

Now deduce $s(G) \le a^*(n)$:
- If $n = 1$, clearly $s(G) \le |V| = 1 = a^*(1)$.
- If $n \ge 2$, let $\ell = \lfloor \log_2(n - 1) \rfloor$. By definition of $\lfloor \log_2 \rfloor$,
  $$2^\ell \le n - 1 < n \le 2^{n - s(G)}.$$
  Since $t \mapsto 2^t$ is strictly increasing on $\mathbb{N}$, we obtain $\ell < n - s(G)$, i.e., $\ell + 1 \le n - s(G)$, and hence
  $$s(G) \le n - 1 - \ell = n - 1 - \lfloor \log_2(n - 1) \rfloor = a^*(n). \quad \square$$

*(Remark: Notice that $\lfloor \log_2(n - 1) \rfloor + 1 = \lceil \log_2 n \rceil$ for all $n \ge 2$, since $2^\ell \le n - 1 < 2^{\ell+1} \iff 2^\ell < n \le 2^{\ell+1}$.)*

### 3.3 Sufficiency: Explicit Construction for Every $1 \le k \le a^*(n)$

**Lemma 3.** For every $n \ge 1$ and every integer $k$ with $1 \le k \le a^*(n)$, there exists an EAD $G$ on $V = \{0, 1, \dots, n-1\}$ with $s(G) = k$.

*Proof.*

**Case 1: $n = 1$.** Then $a^*(1) = 1$, so $k = 1$. The empty digraph on $V = \{0\}$ has no edges, is trivially acyclic and extensional ($|V| = 1$), and its unique vertex $0$ has in-degree $0$, giving $s(G) = 1$.

**Case 2: $n \ge 2$.** Let $\ell = \lfloor \log_2(n - 1) \rfloor$ and set $r = n - k$ (the target number of non-sources). We first verify the three bounds $1 \le r < n \le 2^r$:
1. Since $k \ge 1$, we have $r = n - k \le n - 1 < n$.
2. Since $k \le a^*(n) = n - 1 - \ell$, we first observe that $\ell + 1 \le 2^\ell \le n - 1$ (using the elementary inequality $t + 1 \le 2^t$ for all $t \ge 0$), so $n - 1 - \ell \ge 1$ and $r = n - k \ge \ell + 1 \ge 1$.
3. By definition of $\ell = \lfloor \log_2(n - 1) \rfloor$, we have $n - 1 < 2^{\ell + 1}$, i.e., $n \le 2^{\ell + 1} \le 2^r$.

Now identify subsets of $R = \{0, 1, \dots, r - 1\}$ with their binary bitmasks in $\{0, 1, \dots, 2^r - 1\}$ via
$$B(x) = \left\{j \in \{0, \dots, r - 1\} : \left\lfloor \frac{x}{2^j} \right\rfloor \equiv 1 \pmod 2\right\}.$$
Because $x \mapsto B(x)$ is a bijection from $\{0, 1, \dots, 2^r - 1\}$ onto $\mathcal{P}(R)$, distinct integers in $\{0, \dots, 2^r - 1\}$ yield distinct subsets of $R$.

Define the ordered list of $2^r$ bitmasks
$$M = P \mathbin{\Vert} A,$$
where:
- $P = \bigl[2^0 - 1,\; 2^1 - 1,\; \dots,\; 2^{r-1} - 1\bigr]$ (length $r$), and
- $A$ consists of all elements of $\{0, 1, \dots, 2^r - 1\} \setminus P$ listed in **decreasing** order.

Observe the key properties of $M$:
1. Every element of $P$ satisfies $2^i - 1 \le 2^{r-1} - 1 < 2^r - 1 < 2^r$, and $P$ has $r$ distinct elements.
2. Therefore $M$ is a permutation of $\{0, 1, \dots, 2^r - 1\}$ (length $2^r \ge n$, pairwise distinct entries, all $< 2^r$).
3. For every $0 \le i < r$, $M[i] = 2^i - 1$, whose decoded subset is
   $$B(2^i - 1) = \{0, 1, \dots, i - 1\}.$$
4. Because $2^r - 1$ is the largest element of $\{0, \dots, 2^r - 1\}$ and $2^r - 1 \notin P$, the first element of $A$ is $2^r - 1$. Hence
   $$M[r] = 2^r - 1, \qquad B(M[r]) = \{0, 1, \dots, r - 1\} = R.$$

Now define the digraph $G = (V, E)$ on $V = \{0, 1, \dots, n - 1\}$ by setting the out-neighborhood of each vertex $u \in V$ to be
$$N^+(u) = B(M[u]) \subseteq R = \{0, 1, \dots, r - 1\}$$
(valid since $u < n \le 2^r = |M|$). We verify all four required properties:

1. **Strict index decrease (hence loopless and acyclic):**
   Let $(u, v) \in E$, so $v \in B(M[u]) \subseteq R$.
   - If $u < r$, then $v \in B(2^u - 1) = \{0, 1, \dots, u - 1\}$, so $v < u$.
   - If $u \ge r$, then $v \in R = \{0, 1, \dots, r - 1\}$, so $v < r \le u$, hence $v < u$.

   Thus every directed edge $(u, v) \in E$ satisfies $v < u$. In particular, $G$ has no self-loops, and along any non-empty directed walk $u = w_0 \to w_1 \to \dots \to w_t$ ($t \ge 1$) we have $w_t < w_0$, so $w_t \neq w_0$. Hence $G$ is **acyclic**.

2. **Extensionality:**
   Suppose $u, v \in V$ satisfy $N^+(u) = N^+(v)$. Then $B(M[u]) = B(M[v])$. Since $M[u], M[v] < 2^r$ and $x \mapsto B(x)$ is injective on $\{0, \dots, 2^r - 1\}$, we get $M[u] = M[v]$. Since the entries of $M$ are pairwise distinct, $u = v$. Hence $G$ is **extensional**.

3. **Exact source set $S(G) = \{r, r + 1, \dots, n - 1\}$:**
   - For every $v \in \{0, 1, \dots, r - 1\}$: since $r < n$, vertex $r \in V$ exists and $N^+(r) = B(M[r]) = B(2^r - 1) = \{0, \dots, r - 1\} \ni v$. Hence $(r, v) \in E$, so $v$ is **not** a source.
   - For every $v \in \{r, r + 1, \dots, n - 1\}$: for every $u \in V$, $N^+(u) \subseteq \{0, \dots, r - 1\}$, so $v \notin N^+(u)$. Hence $v$ has in-degree $0$ and **is** a source.

4. **Exact source count:**
   $$s(G) = |\{r, r + 1, \dots, n - 1\}| = n - r = k.$$

This completes the proof of Lemma 3 and Theorem 1. $\square$

---

## 4. Verification of All Six Conjectured Formulas on OEIS A182220

Theorem 1 establishes $a(1) = 1$ and $a(n) = n - 1 - \lfloor \log_2(n - 1) \rfloor$ for all $n \ge 2$. Every conjectured formula recorded on [OEIS A182220](https://oeis.org/A182220) follows immediately as a corollary (all six are also formally proved in Lean 4 in [OEISA182220.lean](lean/OEISA182220.lean)):

1. **Antti Karttunen (Aug 17, 2013):**
   For all $n \ge 2$ (stated for $n \ge 3$ on OEIS),
   $$a(n) = n - 1 - \lfloor \log_2(n - 1) \rfloor = n - 1 - \mathrm{A000523}(n - 1).$$
   Karttunen also states the restatement $a(n) = \mathrm{A083058}(n - 1) + 1$ for $n \ge 3$. That restatement holds specifically for $n \ge 3$ (since $\mathrm{A083058}(m) = m - 1 - \lfloor \log_2 m \rfloor$ for all $m \ge 2$, while $\mathrm{A083058}(1) = 1$, which would give $2 \neq 1 = a(2)$ at $n = 2$). Note that the Lean 4 formalization (`a182220_karttunen`) proves the logarithmic identity $a(n) = n - 1 - \lfloor \log_2(n - 1) \rfloor$ for all $n \ge 2$ directly without defining the matrix-eigenvalue sequence $\mathrm{A083058}$.

2. **Wesley Ivan Hurt (Feb 02, 2014):**
   $a(1) = 1$, and for all $n \ge 2$,
   $$a(n) = n - 1 - \sum_{i=1}^{n} \operatorname{sign}\!\left(\left\lfloor \frac{n - 1}{2^i} \right\rfloor\right).$$
   *Proof.* Let $m = n - 1 \ge 1$ and $\ell = \lfloor \log_2 m \rfloor$. Since $2^i \le m \iff i \le \ell$ and $\ell < 2^\ell \le m < n$, the term $\operatorname{sign}(\lfloor m / 2^i \rfloor)$ equals $1$ for $1 \le i \le \ell$ and $0$ for $\ell < i \le n$. Thus the sum equals $\ell = \lfloor \log_2(n - 1) \rfloor$. $\square$

3. **Paul Barry (Mar 07, 2017):**
   For all $n \ge 1$,
   $$a(n) = n - \sum_{k=0}^{n-2} \mathrm{A036987}(k),$$
   where $\mathrm{A036987}(k) = 1$ if $k = 2^j - 1$ for some $j \ge 0$, and $0$ otherwise.
   *Proof.* For $n = 1$, the empty sum gives $1 - 0 = 1 = a(1)$. For $n \ge 2$, the indices $k \in \{0, \dots, n - 2\}$ with $k + 1 = 2^j$ correspond bijectively to powers of $2$ in $\{1, \dots, n - 1\}$, i.e., $j \in \{0, 1, \dots, \lfloor \log_2(n - 1) \rfloor\}$, of which there are $\lfloor \log_2(n - 1) \rfloor + 1$. Subtracting from $n$ gives $n - 1 - \lfloor \log_2(n - 1) \rfloor = a(n)$. $\square$

4. **Yuchun Ji (Mar 22, 2021):**
   For all $n \ge 1$, $a(n + 1)$ equals the exact number of distinct possible heights (measured in edges, so a $1$-node tree has height $0$) of rooted binary trees with $n$ nodes.
   *Proof.* Let $T$ be a rooted binary tree (each node having at most two ordered children, left and right) with $n = |T| \ge 1$ nodes, and let $d(T) \ge 1$ be the number of nodes on a longest root-to-leaf path, so its edge-height is $h(T) = d(T) - 1$.
   - *Necessity ($\lfloor \log_2 n \rfloor \le h(T) \le n - 1$):* By structural induction on binary trees (including the empty tree with $|T| = 0, d(T) = 0$):
     - $d(T) \le |T|$: trivial for the empty tree; for $T = \mathrm{node}(L, R)$, $d(T) = 1 + \max(d(L), d(R)) \le 1 + |L| + |R| = |T|$. Thus $h(T) = d(T) - 1 \le n - 1$.
     - $|T| + 1 \le 2^{d(T)}$: trivial for the empty tree ($1 \le 1$); for $T = \mathrm{node}(L, R)$, $|L| + 1 \le 2^{d(L)} \le 2^{\max(d(L), d(R))}$ and $|R| + 1 \le 2^{d(R)} \le 2^{\max(d(L), d(R))}$, so $|T| + 1 = (|L| + 1) + (|R| + 1) \le 2 \cdot 2^{\max(d(L), d(R))} = 2^{d(T)}$. Thus $2^{\lfloor \log_2 n \rfloor} \le n < 2^{h(T) + 1}$, whence $\lfloor \log_2 n \rfloor \le h(T)$.
   - *Sufficiency (every $h$ with $\lfloor \log_2 n \rfloor \le h \le n - 1$ is realized):* Equivalently, we show by strong induction on $d \ge 0$ that for every pair $(d, n)$ satisfying $d \le n$ and $n + 1 \le 2^d$, there exists a binary tree $T$ with $|T| = n$ and $d(T) = d$.
     - For $d = 0$, $n + 1 \le 1$ forces $n = 0$, realized by the empty tree.
     - For $d = d' + 1 \ge 1$, set $n_L = \min(n - 1, 2^{d'} - 1)$ and $n_R = (n - 1) - n_L$. Then $d' \le n_L$ (since $d' \le n - 1$ and $d' \le 2^{d'} - 1$) and $n_L + 1 \le 2^{d'}$, so by the induction hypothesis there is a tree $L$ with $|L| = n_L$ and $d(L) = d'$. Moreover, $n_R + 1 \le 2^{d'}$ (trivially if $n_R = 0$, and otherwise $n_R = n - 2^{d'}$ so $n_R + 1 = n + 1 - 2^{d'} \le 2^{d' + 1} - 2^{d'} = 2^{d'}$). Setting $d_R = \min(n_R, d') \le d'$, we have $d_R \le n_R$ and $n_R + 1 \le 2^{d_R}$ (using $n_R + 1 \le 2^{n_R}$ when $n_R \le d'$, and $n_R + 1 \le 2^{d'}$ when $d' < n_R$). By the induction hypothesis there is a tree $R$ with $|R| = n_R$ and $d(R) = d_R \le d'$. Then $T = \mathrm{node}(L, R)$ has $|T| = 1 + n_L + n_R = n$ and $d(T) = 1 + \max(d', d_R) = d' + 1 = d$.
     - Applying this with $d = h + 1$ for any $\lfloor \log_2 n \rfloor \le h \le n - 1$ gives $d \le n$ and $n + 1 \le 2^{\lfloor \log_2 n \rfloor + 1} \le 2^d$, yielding an $n$-node binary tree of exact edge-height $h$.
   - *Exact count:* The set of realizable heights of $n$-node binary trees is precisely $\{\lfloor \log_2 n \rfloor, \lfloor \log_2 n \rfloor + 1, \dots, n - 1\}$, whose cardinality is
     $$(n - 1) - \lfloor \log_2 n \rfloor + 1 = n - \lfloor \log_2 n \rfloor = (n + 1) - 1 - \lfloor \log_2((n + 1) - 1) \rfloor = a(n + 1).$$
   (Formally proved in Lean 4 as `isRealizableBinTreeHeight_iff` and `a182220_ji_binTree_heights`.) $\square$

5. **Omar E. Pol (Sep 30, 2021):**
   For all $n \ge 1$, $a(n)$ is the $n$-th partial sum of $\mathrm{A347523}$ (the indicator function of non-powers of $2$, starting at offset $0$ with $\mathrm{A347523}(0) = 1$), i.e.,
   $$a(n) = \sum_{k=0}^{n-1} \mathbf{1}_{k \text{ is not a power of } 2}.$$
   *Proof.* For $n = 1$, $0$ is not a power of $2$, giving $1 = a(1)$. For $n \ge 2$, the set $\{0, 1, \dots, n - 1\}$ has $n$ elements, of which exactly $\lfloor \log_2(n - 1) \rfloor + 1$ are powers of $2$ ($2^0, 2^1, \dots, 2^{\lfloor \log_2(n - 1) \rfloor}$), leaving $n - 1 - \lfloor \log_2(n - 1) \rfloor = a(n)$ non-powers of $2$. $\square$

6. **Alexander Krivilev (Aug 13, 2026):**
   $a(1) = 1$, and for all $n \ge 2$,
   $$a(n) = \mathrm{A001855}(n - 1) - \mathrm{A061168}(n - 1) + 1,$$
   where $\mathrm{A001855}(m) = \sum_{k=1}^{m} \lceil \log_2 k \rceil$ and $\mathrm{A061168}(m) = \sum_{k=1}^{m} \lfloor \log_2 k \rfloor$.
   *Proof.* For every $k \ge 1$, $\lceil \log_2 k \rceil - \lfloor \log_2 k \rfloor$ equals $0$ if $k$ is a power of $2$ and $1$ otherwise (i.e., $\mathrm{A347523}(k)$). Summing over $k = 1, \dots, n - 1$ and adding $1 = \mathrm{A347523}(0)$ yields
   $$\mathrm{A001855}(n - 1) - \mathrm{A061168}(n - 1) + 1 = \sum_{k=0}^{n-1} \mathrm{A347523}(k) = a(n). \quad \square$$

---

## 5. References

1. A. Policriti and A. I. Tomescu, *Counting extensional acyclic digraphs*, Information Processing Letters 111(16) (2011), 787–791, DOI: `10.1016/j.ipl.2011.05.014`.
2. S. Wagner, *Asymptotic enumeration of extensional acyclic digraphs*, Proceedings of the SIAM Meeting on Analytic Algorithmics and Combinatorics (ANALCO12), 2012, 1–8; full version in Algorithmica 66(4) (2013), 829–847.
3. OEIS Foundation Inc., Entry [A182220](https://oeis.org/A182220) (*Largest number k such that there exists an extensional acyclic digraph on n labeled nodes with k sources*) and Entry [A182162](https://oeis.org/A182162) (*Triangle read by rows: number of extensional acyclic digraphs on n labeled nodes with k sources*).
