# A leaf-heavy odd ordinary base needs too many unsigned marks

Use the [sparse integer gauge](../2026-12-07-order-325-small-bases-and-gauges/PROOF.md), [high-pair common-neighbor bounds](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md), and [site mark constants](../2026-12-07-order-325-balanced-trace-budget/PROOF.md). Fix an all-odd ordinary bipartite base with sides \(a\le b\), \(v=a+b\ge18\), and \(m\) edges. Let \(N\) be the number of graph lows, \(N=171\) or \(241\), and \(M=35\) or \(39\) respectively. Each low may be represented by at most two signed unit marks in the base coordinates. Let \(U,V\) be the constants for degree plus total signed marks on the \(a\)- and \(b\)-sides; \(U+V=M\).

A site of degree greater than one cannot be negatively marked because all its neighbors would need positive marks. For a degree-one site \(j\), a negative mark requires exactly one positive mark at its unique neighbor \(i\), so the projection pattern of any such low is fixed. Its squared projection is \(\lambda=2-4/v\): the two marks have opposite sign on opposite sides, giving alternating count of absolute value two. If three such lows existed, their residuals have norm squared \(3-\lambda\), and pairwise residual dot at most \(1-\lambda\), because their full dot is at most one. Their residual sum would have squared norm at most \(3(3-\lambda)+6(1-\lambda)=15-9\lambda<0\) for \(v\ge18\). Hence for each leaf the negative count \(n_j\) is at most two.

## Common neighbors force negative leaf marks

Let a site \(i\) on the \(a\)-side have two different leaf neighbors \(j,k\). Their two associated highs are adjacent and share \(d_i-2\) other highs in the clique at \(i\). The site \(i\) has odd degree at least three and cannot be negatively marked, so exactly \(U-d_i\) lows mark it. Such lows see both private highs unless they have a negative mark at \(j\) or \(k\). The two highs therefore share at least \(U-2-n_j-n_k\) graph neighbors. The upper bound for adjacent highs is \(H-9=M-11\) (24 or 28), so
\[
V+n_j+n_k\ge9.
\]
If any hub has at least two leaves, this proves \(V\ge5\). For a hub with \(s_i\ge2\) leaves, summing the pair inequalities gives \(2\sum_{j\text{ leaf at }i}n_j\ge s_i\max(0,9-V)\).

Let \(L_b\) denote the number of leaves on the \(b\)-side. Because all nonleaves have degree at least three, \(L_b\ge\lceil(3b-m)/2\rceil\). At most \(a\) leaves can be at hubs with exactly one leaf. Thus if
\[
D=\max\bigl(0,\lceil(3b-m)/2\rceil-a\bigr)>0,
\]
there are at least \(D\) leaves belonging to hubs with at least two leaves. Also \(D\le b-a\) in any actual base. The total unsigned mark count in the base equals the total signed marks plus twice the number of negatives. It is at most \(2N\). Consequently
\[
2N\ge aM+(b-a)V-2m+D\max(0,9-V).
\]
The right side is nondecreasing for \(V\ge5\), since its slopes on either side of 9 are \(b-a-D\) and \(b-a\), both nonnegative. Setting \(V=5\) gives the necessary inequality
\[
2N\ge aM+5(b-a)-2m+4D.
\]

For \(a=6,b=70,m=84,M=39,N=241\), at least 63 vertices on the \(b\)-side are leaves, so \(D=57\). The right side is \(234+320-168+228=614\), exceeding \(2N=482\). Hence this component profile is impossible. The inequality is component-local and applies whether or not other high components occur.
