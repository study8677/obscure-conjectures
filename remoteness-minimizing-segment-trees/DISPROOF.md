# Disproof of the Allie–Du Preez–Hefty–Mafunda Conjecture on Remoteness-Minimizing Trees with Given Segment Sequence

## 1. Conjecture Statement

Let $T = (V, E)$ be a finite tree of order $n = |V| \ge 2$. The **transmission** of a vertex $v \in V$ is
$$\sigma(v, T) = \sum_{u \in V} d_T(v, u),$$
its **average distance** is $\overline{\sigma}(v, T) = \frac{\sigma(v, T)}{n - 1}$, and the **remoteness** of $T$ is
$$\rho(T) = \max_{v \in V} \overline{\sigma}(v, T) = \frac{1}{n - 1} \max_{v \in V} \sigma(v, T).$$

A **branch vertex** of $T$ is a vertex of degree at least $3$, and a **leaf** (or pendant vertex) has degree $1$. A **segment** of $T$ is a maximal path whose internal vertices all have degree $2$ and whose endpoints are leaves or branch vertices; its **length** is its number of edges. The **segment sequence** of $T$ is the non-increasing sequence $D = (\ell_1, \ell_2, \dots, \ell_k)$ of lengths of all segments of $T$. A tree with segment sequence $D$ is called a **$D$-tree**; a tree with maximum degree $\Delta$ and $h$ branch vertices is called a **$(\Delta, h)$-tree** (a $(\Delta, 1)$-tree is **starlike**). Every $D$-tree has the same order $n = 1 + \sum_{i=1}^k \ell_i$, so minimizing $\rho(T)$ over $D$-trees is equivalent to minimizing $M(T) := \max_{v \in V} \sigma(v, T)$.

In *Proximity and Remoteness in Trees with given Segment Sequence* (arXiv:2611.27685, November 2026), Imran Allie, Brandon Du Preez, Zion Hefty, and Sonwabile Mafunda proposed:

> **Conjecture 4.4 (Allie–Du Preez–Hefty–Mafunda, arXiv:2611.27685).**  
> Let $D = (\ell_1, \ell_2, \dots, \ell_k)$ be a segment sequence. Then the $D$-tree with minimum remoteness is starlike or a $(\Delta, 2)$-$D$-tree.

**Result.** Conjecture 4.4 is **false**. We exhibit explicit segment sequences $D$ and $(\Delta, 3)$-$D$-trees $T^*$ whose remoteness is strictly smaller than that of *every* $D$-tree with at most $2$ branch vertices (and hence every remoteness-minimizing $D$-tree must have at least $3$ branch vertices). Among the three counterexamples reported here, the smallest in order has $n = 125$ ($k = 13$ segments), the one with the fewest distinct segment lengths has $4$ distinct values ($n = 211, k = 10$), and the one with the fewest segments has $k = 8$ ($n = 580$). All three counterexamples—together with the underlying graph-theoretic foundations—are **100% formally verified in Lean 4** with zero external dependencies and standard axioms only.

---

## 2. Main Counterexample ($n = 125$, $k = 13$)

Consider the segment sequence of length $k = 13$:
$$D_{125} = (50,\, 21,\, 10,\, 10,\, 9,\, 9,\, 9,\, 1,\, 1,\, 1,\, 1,\, 1,\, 1).$$
Every $D_{125}$-tree has order
$$n = 1 + \sum D_{125} = 1 + 124 = 125,$$
and segment-triangular constant
$$C(D_{125}) := \sum_{\ell \in D_{125}} \frac{\ell(\ell + 1)}{2} = 1275 + 231 + 2\cdot 55 + 3\cdot 45 + 6\cdot 1 = 1757.$$

### 2.1 Construction of the $(7, 3)$-$D_{125}$-tree $T_{125}$

Form a tree $T_{125}$ with $3$ branch vertices $b_0, b_1, b_2$ joined into a spine
$$b_0 \xrightarrow{\;50\;} b_1 \xrightarrow{\;21\;} b_2$$
by two non-pendant segments of lengths $L_1 = 50$ and $L_2 = 21$, and attach pendant segments:
- at $b_0$: $P_0 = [9, 9, 9]$ (sum $S_0 = 27$, degree $\deg(b_0) = 1 + 3 = 4$),
- at $b_1$: $P_1 = [10, 10]$ (sum $S_1 = 20$, degree $\deg(b_1) = 2 + 2 = 4$),
- at $b_2$: $P_2 = [1, 1, 1, 1, 1, 1]$ (sum $S_2 = 6$, degree $\deg(b_2) = 1 + 6 = 7$).

Then $T_{125}$ is a tree of order $125$, has exactly $3$ branch vertices ($b_0, b_1, b_2$) with maximum degree $\Delta = 7$, and has segment sequence $D_{125}$.

### 2.2 Exact Max Transmission of $T_{125}$

For any tree $T$, every vertex of degree $\ge 2$ has a neighbor with strictly larger transmission (Observation 2.7 / Observation 3 of arXiv:2611.27685, proved formally as `tree_nonleaf_not_max`), so $M(T) = \max_{v \in V} \sigma(v, T)$ is attained at a leaf.

In any 3-branch tree with spine $b_0 \xrightarrow{L_1} b_1 \xrightarrow{L_2} b_2$ and pendant lists $P_0, P_1, P_2$ (with sums $S_0, S_1, S_2$), summing distances from a leaf $u$ on a pendant segment of length $p$ over the disjoint non-start vertex blocks of all segments gives:
- If $u$ is attached to $b_0$:
  $$\sigma(u) = C(D) + L_1(L_2 + S_1 + S_2) + L_2 S_2 + p(n - 1 - p).$$
- If $u$ is attached to $b_1$:
  $$\sigma(u) = C(D) + L_1 S_0 + L_2 S_2 + p(n - 1 - p).$$
- If $u$ is attached to $b_2$:
  $$\sigma(u) = C(D) + L_2(L_1 + S_1 + S_0) + L_1 S_0 + p(n - 1 - p).$$

Evaluating on $T_{125}$ ($C = 1757$, $n - 1 = 124$, $L_1 = 50$, $L_2 = 21$, $S_0 = 27$, $S_1 = 20$, $S_2 = 6$):
- Every leaf at $b_0$ ($p = 9$):
  $$\sigma = 1757 + 50(21 + 20 + 6) + 21 \cdot 6 + 9(124 - 9) = 1757 + 2350 + 126 + 1035 = \mathbf{5268}.$$
- Every leaf at $b_1$ ($p = 10$):
  $$\sigma = 1757 + 50 \cdot 27 + 21 \cdot 6 + 10(124 - 10) = 1757 + 1350 + 126 + 1140 = \mathbf{4373}.$$
- Every leaf at $b_2$ ($p = 1$):
  $$\sigma = 1757 + 21(50 + 20 + 27) + 50 \cdot 27 + 1(124 - 1) = 1757 + 2037 + 1350 + 123 = \mathbf{5267}.$$

Therefore,
$$M(T_{125}) = \mathbf{5268}, \qquad \rho(T_{125}) = \frac{5268}{124} = \frac{1317}{31} \approx 42.483871.$$

---

## 3. Complete Elementary Proof That Every $D_{125}$-Tree with $\le 2$ Branch Vertices Has $M(T) \ge 5270$

Let $T$ be *any* $D_{125}$-tree with $h \le 2$ branch vertices.

### Case $h = 0$ (No Branch Vertices)
A tree with maximum degree $\le 2$ is a path and has at most $1$ segment, contradicting $|D_{125}| = 13 > 1$.

### Case $h = 1$ (Starlike $D_{125}$-Tree)
All $13$ segments are pendant at the unique branch vertex. The leaf at the end of the segment of length $50$ has transmission
$$\sigma = C(D_{125}) + 50(124 - 50) = 1757 + 3700 = \mathbf{5457} > 5268.$$
Hence $M(T) \ge 5457$ (with equality for the unique starlike $D_{125}$-tree), giving $\rho(T) = \frac{5457}{124} \approx 44.008065$.

### Case $h = 2$ (Every $(\Delta, 2)$-$D_{125}$-Tree)
Let $b_1, b_2$ be the two branch vertices of $T$. Because $T$ is a tree, there is a unique non-pendant bridge segment between $b_1$ and $b_2$ of some length $L \in D_{125}$, and the remaining $12$ segments partition into two multisets $A$ (pendant at $b_1$, $|A| \ge 2$) and $B$ (pendant at $b_2$, $|B| \ge 2$) such that $\{L\} \uplus A \uplus B = D_{125}$. Let $S_A = \sum A$ and $S_B = \sum B$. For every $p_A \in A$ and $p_B \in B$, the corresponding leaves satisfy:
$$M(T) \ge 1757 + L \cdot S_B + p_A(124 - p_A), \qquad M(T) \ge 1757 + L \cdot S_A + p_B(124 - p_B).$$

We show $M(T) \ge 5270$ in four elementary subcases:

1. **$L \ne 50$.** Then $50 \in A \cup B$. Evaluating at the leaf of segment $50$ immediately gives
   $$M(T) \ge 1757 + 50(124 - 50) = 5457 \ge 5270.$$

2. **$L = 50$.** Then $S_A + S_B = 124 - 50 = 74$, and $21 \in A \cup B$. By symmetry between $b_1$ and $b_2$, assume without loss of generality that $21 \in B$.
   Evaluating at the leaf of segment $21 \in B$ yields
   $$M(T) \ge 1757 + 50 S_A + 21(124 - 21) = 3920 + 50 S_A.$$
   - If $S_A \ge 27$, then $M(T) \ge 3920 + 50 \cdot 27 = \mathbf{5270}$.
   - Otherwise, **$S_A \le 26$**. Since $50$ is the bridge and $21 \in B$, every element of $A$ lies in $\{10, 9, 1\}$, and $A$ is a submultiset of $\{10, 10, 9, 9, 9, 1, 1, 1, 1, 1, 1\}$ with $|A| \ge 2$.
     - **Subcase 2a ($10 \in A$):**
       $$M(T) \ge 1757 + 50(74 - S_A) + 10(124 - 10) = 6597 - 50 S_A \ge 6597 - 50 \cdot 26 = \mathbf{5297} \ge 5270.$$
     - **Subcase 2b ($10 \notin A$ and $9 \in A$):** Now $A$ consists only of $9$'s and at most six $1$'s. Because $S_A \le 26 < 3 \cdot 9 = 27$, $A$ can contain at most two $9$'s, and hence $S_A \le 2 \cdot 9 + 6 \cdot 1 = 24$. Therefore
       $$M(T) \ge 1757 + 50(74 - 24) + 9(124 - 9) = 1757 + 2500 + 1035 = \mathbf{5292} \ge 5270.$$
     - **Subcase 2c ($10 \notin A$ and $9 \notin A$):** Now $A$ consists solely of $1$'s (at least two, at most six), so $1 \in A$ and $S_A \le 6$. Therefore
       $$M(T) \ge 1757 + 50(74 - 6) + 1(124 - 1) = 1757 + 3400 + 123 = \mathbf{5280} \ge 5270.$$

In every case, $M(T) \ge 5270 > 5268 = M(T_{125})$, and thus
$$\rho(T_{125}) = \frac{5268}{124} < \frac{5270}{124} \le \rho(T).$$
(The bound $5270$ is sharp over all $522$ non-isomorphic $(\Delta, 2)$-$D_{125}$-trees, attained uniquely at $L = 50$, $A = \{9, 9, 9\}$, $B = \{21, 10, 10, 1^6\}$.) $\blacksquare$

---

## 4. Additional Counterexamples (All Formally Verified in Lean 4)

| Example (among the three reported) | Segment Sequence $D$ | $n$ | $k$ | Distinct values | Witness $(L_1, L_2; P_0, P_1, P_2)$ | $M(h=1)$ | $\min M(h=2)$ | $M(T^*)$ ($h=3$) | Margin in $M$ |
| :--- | :--- | ---: | ---: | ---: | :--- | ---: | ---: | ---: | ---: |
| **Smallest order reported** (`disproof_D125`) | $[50, 21, 10^2, 9^3, 1^6]$ | $125$ | $13$ | $5$ | $(50, 21;\, [9^3],\, [10^2],\, [1^6])$ | $5457$ | $5270$ | **$5268$** | $2$ |
| **Fewest distinct lengths reported** (`disproof_D211`) | $[127, 42, 12^3, 1^5]$ | $211$ | $10$ | **$4$** | $(127, 42;\, [12^2],\, [12],\, [1^5])$ | $19811$ | $19374$ | **$19373$** | $1$ |
| **Fewest segments reported** (`disproof_D580`) | $[336, 193, 27, 10^2, 1^3]$ | $580$ | **$8$** | $5$ | $(336, 193;\, [10^2],\, [27],\, [1^3])$ | $157476$ | $157046$ | **$157045$** | $1$ |

*Note:* Both the Lean 4 lower bounds and the Python enumeration are exhaustive over all $D$-trees with $h \le 2$ **for each fixed segment sequence $D$**, not globally across all possible segment sequences. The labels above compare the three counterexamples reported here rather than claiming global minimality over all counterexample sequences.

---

## 5. Why the Authors' Computer Search Missed $(\Delta, 3)$-Tree Counterexamples

In Section 4 of arXiv:2611.27685, the authors explain the computational evidence behind Conjecture 4.4: they searched segment sequences of the form
$$D = (L_1, L_2, \underbrace{\ell, \ell, \dots, \ell}_{m \text{ times}}), \qquad L_1 > L_2 > \ell,$$
and found no $(\Delta, 3)$-$D$-tree minimizing remoteness. In fact, we can prove analytically that **no $(\Delta, 3)$-tree counterexample can ever exist in this two-parameter family**:

**Proposition.** *Let $D = (L_1, L_2, \ell, \dots, \ell)$ with $L_1 \ge L_2 > \ell > 0$ and $m \ge 5$ copies of $\ell$, and let $T_3$ be any $(\Delta, 3)$-$D$-tree. Then there exists a starlike or $(\Delta, 2)$-$D$-tree $T'$ with $\rho(T') < \rho(T_3)$.*

*Proof.* By Lemma 4.1 of arXiv:2611.27685 (the starring lemma), if any segment of length $\ell$ is non-pendant in $T_3$, starring it yields a $D$-tree with strictly smaller remoteness (and fewer branch vertices; repeating if needed reaches $h \le 2$). Otherwise, $L_1$ and $L_2$ are the two non-pendant segments of $T_3$, forming a spine $b_0 \xrightarrow{L_1} b_1 \xrightarrow{L_2} b_2$ with $a \ge 2$, $b \ge 1$, $r \ge 2$ pendants of length $\ell$ at $b_0, b_1, b_2$ ($a + b + r = m$, $n - 1 = L_1 + L_2 + m\ell$). Subtracting $C(D)$, the transmission excesses at pendant leaves attached to $b_0$ and $b_2$ are:
$$V_0 = L_1(L_2 + (m - a)\ell) + L_2 r\ell + \ell(n - 1 - \ell), \qquad V_2 = L_2(L_1 + (m - r)\ell) + L_1 a\ell + \ell(n - 1 - \ell).$$
Let $T_1$ be the unique starlike $D$-tree, whose maximum transmission excess is $V_{\text{star}} = M(T_1) - C(D) = L_1(L_2 + m\ell)$. If $M(T_1) < M(T_3)$ (so $\rho(T_1) < \rho(T_3)$), we are done; otherwise $V_0 \le M(T_3) - C(D) \le M(T_1) - C(D) = V_{\text{star}}$, which rearranges to
$$L_2 r\ell + \ell(n - 1 - \ell) \le a L_1 \ell. \tag{$\star$}$$
Now consider the $(\Delta, 2)$-$D$-trees $T_2(a')$ ($2 \le a' \le m - 1$) with bridge $L_1$, $a'$ pendants of length $\ell$ on side $A$, and $\{L_2\}$ plus $m - a'$ pendants of length $\ell$ on side $B$. Their two side excesses are
$$W_A(a') = L_1(L_2 + (m - a')\ell) + \ell(n - 1 - \ell), \qquad W_B(a') = L_1 a'\ell + L_2(L_1 + m\ell).$$
Observe the exact sum identity:
$$W_A(a') + W_B(a') = (V_0 + V_2) - \ell(n - 1 - \ell).$$
- **Case 1: $W_B(2) \ge W_A(2)$.** Then $M(T_2(2)) - C(D) = W_B(2)$, and by $(\star)$,
  $$W_B(2) - V_2 = (2 - a)L_1\ell + L_2 r\ell - \ell(n - 1 - \ell) \le 2L_1\ell - 2\ell(n - 1 - \ell) = -2\ell(L_2 + (m - 1)\ell) < 0.$$
  Thus $\rho(T_2(2)) < \rho(T_3)$.
- **Case 2: $W_A(m - 1) \ge W_B(m - 1)$.** Since $a \le m - 3 < m - 1$,
  $$M(T_2(m - 1)) - C(D) = W_A(m - 1) = L_1(L_2 + \ell) + \ell(n - 1 - \ell) < V_0,$$
  so $\rho(T_2(m - 1)) < \rho(T_3)$.
- **Case 3: $W_A(2) > W_B(2)$ and $W_A(m - 1) < W_B(m - 1)$.** As $a'$ increments by $1$, $W_A - W_B$ drops by $2L_1\ell$, so there exists $a^* \in \{2, \dots, m - 1\}$ with $|W_A(a^*) - W_B(a^*)| \le L_1\ell$. Since $n - 1 - \ell > L_1$,
  $$2\max(W_A(a^*), W_B(a^*)) = W_A(a^*) + W_B(a^*) + |W_A(a^*) - W_B(a^*)| \le (V_0 + V_2 - \ell(n - 1 - \ell)) + L_1\ell < V_0 + V_2 \le 2\max(V_0, V_2).$$
  Hence $\rho(T_2(a^*)) < \rho(T_3)$. $\blacksquare$

This excludes the two-parameter multiplicity pattern $(L_1, L_2, \ell, \dots, \ell)$ for $(\Delta, 3)$-trees (not every sequence with $\le 3$ distinct lengths in general) and clarifies the structural mechanism behind our counterexamples: introducing two distinct pendant scales (medium pendants $P_0$ at $b_0$ versus short unit pendants $P_2$ at $b_2$, as in $D_{211} = [127, 42, 12^3, 1^5]$) both creates a discrete sum-gap barrier that blocks balanced $(\Delta, 2)$ partitions and lowers the leaf penalty at $b_2$ from $p_0(n - 1 - p_0)$ down to $1 \cdot (n - 2)$.

---

## 6. Lean 4 Formalization Architecture

The repository contains a complete, self-contained, zero-dependency Lean 4 (`v4.36.0`) formalization built entirely from first principles:

- [`Remoteness/Graph.lean`](Remoteness/Graph.lean): `SimpleGraph n`, `Walk`, loop-erasure `Walk.toSimple`, `IsConnected`, `IsAcyclic`, `IsTree`, constructive shortest-path distance `graphDist` with full `IsDist` specification, vertex degrees, leaves, branch vertices, `transmission`, `maxTransmission`, `RemotenessLt`, the tree edge-transmission identity (`tree_edge_transmission_diff`), and `maxTransmission_le_of_leaves` (Observation 3).
- [`Remoteness/Segment.lean`](Remoteness/Segment.lean): Exact definitions of `Seg`, `IsSegmentDecomp`, and `HasSegmentSequence`, plus universal structural lower bounds for *every* starlike $D$-tree (`starlike_maxTransmission_ge`) and *every* $(\Delta, 2)$-$D$-tree (`two_branch_maxTransmission_ge`).
- [`Remoteness/ChainTree.lean`](Remoteness/ChainTree.lean): General parent-pointer trees (`ParentTree`), chain-tiled trees (`ChainTiling`), and the parametric `ThreeBranchSpec` constructor proving `IsTree`, `numBranchVertices = 3`, `HasSegmentSequence`, and the exact closed-form leaf transmissions (`transmission_leaf_P0/P1/P2`, `maxTransmission_le`, `maxTransmission_ge_P0/P2`).
- [`Remoteness/Disproof.lean`](Remoteness/Disproof.lean): Proves `zero_branch_seg_length_le_one`, the full disproof theorems `disproof_D125`, `disproof_D211`, and `disproof_D580`, and the headline theorem:
  ```lean
  theorem conjecture_allie_et_al_false :
      ∃ (D : List Nat) (nStar : Nat) (TStar : SimpleGraph nStar),
        IsTree TStar ∧
        HasSegmentSequence TStar D ∧
        numBranchVertices TStar = 3 ∧
        ∀ (m : Nat) (G : SimpleGraph m),
          IsTree G → HasSegmentSequence G D → numBranchVertices G ≤ 2 →
          RemotenessLt TStar G
  ```
- [`Remoteness.lean`](Remoteness.lean): Root library entrypoint importing all four modules.

Every theorem compiles with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`, and depends strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
