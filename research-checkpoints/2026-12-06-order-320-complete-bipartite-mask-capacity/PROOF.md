# Capacity of low masks in complete bipartite bases

Use the projector notation, mixed edge common-neighbor cap \(U\), parity and total triangle formula from the [complete-base deficit screen](../2026-12-06-order-320-complete-bipartite-budgets/PROOF.md), together with its [center refinement](../2026-12-06-order-320-complete-bipartite-center/PROOF.md). A complete base \(K_{A,B}\) has \(AB\) high marks, mixed degree \(k=c-A-B\) at each mark, total triangle count \(T\), and high-only count \(T_0=\binom{A-1}{2}+\binom{B-1}{2}\) at each mark. Put \(p=p(h)\), \(\delta=bc/320\), \(J_0=b+c-2h-\delta\), and \(M\) the mixed pairing upper bound. The one-low count \(X\) at any mark obeys
\[
X\ge L=\max\left\{T-T_0-\tbinom{k}{2},\ 2(T-T_0)-kU,\ D_0-(ap-k(p-M))\right\},
\]
where \(D_0=(A-1)[p-(A-2+J_0)]+(B-1)[p-(B-2+J_0)]\). The first two bounds count the two-low triangles as in the [pure-five proof](../2026-12-06-order-320-37-38-a4-no-pure-five/PROOF.md). The last is the sum of the high-neighbor deficits: common highs alone give \(D_0\), and each common low on such a pair reduces the deficit by exactly one, giving \(D_0-X\). Thus required one-low triangles summed over marks total at least \(AB L\).

A nonzero low mask has \(i\) selected axes in one part of size \(m\), with the other part of size \(n\), and we assign a full mask to the \(A\)-part. It hits \(z=in\) marks, each with \(n+i-2\) other marked hits along those two host stars, so it contributes \(x=z(n+i-2)\) one-low triangles. In the subspace consisting of the local base span and the residual center line, a low's fixed projection has square
\[
q=i-\frac{i^2}{A+B}+
\frac{(1-in/(A+B))^2}{\,320/c-AB/(A+B)\,}.
\]
Cases with nonpositive residual center square are not used in this screen. If \(q>3\), the mask is impossible. If \(q>1\), at most \(\lfloor2/(q-1)\rfloor\) lows can share this mask: for \(f\) lows the squared norm of their summed fixed projection is \(f^2q\), while the full summed norm is at most \(3f+f(f-1)\), since distinct low pairings are at most one. Also at most \(320-H\) lows can share anything. Multiplying that cap by \(\binom mi\) upper bounds the count of masks of one type, allowing independent occupancy and not using the total population constraint. Zero masks may be omitted since they have no hits or triangle contributions.

The total mixed incidence across high marks is exactly \(ABk\). To upper bound the possible one-low triangles, allocate these incidences in decreasing order of \(x/z\), taking at most \(z\) times the type's capacity and even permitting fractional use. This gives an upper bound: exchanging equal incidence from a lower-ratio type to unused higher-ratio capacity never decreases the total, and the greedy allocation saturates each prefix as far as possible. For the five listed components, that exact upper bound is strictly below \(AB L\). The ledger obtains this independently of any survey of individual low-low adjacency patterns, and does not claim that any surviving shape is realizable.
