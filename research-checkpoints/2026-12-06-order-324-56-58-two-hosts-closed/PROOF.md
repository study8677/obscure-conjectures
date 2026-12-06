# Excluding the degree-56/58 rank-four row by two high hosts

Consider order 324, degrees 56 and 58, roots 1,54,60 with multiplicities 4,134,185, and 98 highs. Put \(P=(L-54I)(L-60I)-10J\) and \(Q=60I-L\). Then \(P\) is a positive semidefinite Gram supported on the eigenvalue-one space, with diagonal 38 on lows and 40 on highs. The \(Q\)-frame splits into the least-root, middle-root and center spaces. Its least-root Gram is \(P/53\), and its center Gram is \((5/27)J\).

For a high with \(k\) low neighbors, the eigenvalue equation \(LP=P\) makes the total neighbor deficit \(\sum_{v\sim u}(40-P_{uv})=40\). A low neighbor costs at least two by Cauchy and integrality. A high neighbor not sharing the same \(P\) vector costs at least one. Thus \(k\le20\), the induced high graph has minimum degree at least 38, and the high's \(P\)-equality class has at least \(19+k\) members.

## The high graph has two hosts

The high principal block of \(Q\) is \(2I+A_H\succeq0\). By the Cameron–Goethals–Seidel–Shult classification every connected component of \(A_H\) is a generalized line graph or has at most 36 vertices. The generalized line graph case represents vertices by edges of a simple graph with petals, where each petal is two parallel edges to a private endpoint, and adjacency means sharing exactly one endpoint. See the [classification and petal formulation](https://doi.org/10.1017/S0963548325100278) and the [exceptional graph bound](https://www2.math.ethz.ch/EMIS/journals/JACO/Volume14_1/t3t576x34637r36t.fulltext.pdf). Since every component here has at least 39 vertices, all components have the petal representation. Use disjoint base vertex sets for separate components.

Call an edge's two endpoints its support. Two disjoint supports have at most four common high neighbors, since each such neighbor chooses one endpoint from each support. No such connecting support can be a doubled petal: the private endpoint of a petal can connect only to its host, and both lie in the same one of the two given supports if the private endpoint lies there. Thus disjoint supports give a nonedge of total codegree at most 24, and \(P_{uv}\le14\) by the nonedge identity \(P_{uv}=\operatorname{codeg}(u,v)-10\).

Consequently supports in one \(P\)-equality class pairwise intersect. A pairwise-intersecting family of two-element supports has a common endpoint unless its distinct supports are the three edges of a triangle. Indeed two distinct supports meet at some \(v\), and a support avoiding \(v\) must be the edge between their other endpoints. A triangle contains no private petal endpoint and so gives at most three vertices in the high graph. Each equality class has at least 19 members; it therefore has a unique common endpoint (its host), not a private endpoint. It has at least ten distinct supports because no support is repeated more than twice.

For two different hosts, choose one support of the first class avoiding the second host. Choose a support of the second class with its other endpoint outside that first support; the ten distinct supports ensure these choices exist. This gives a disjoint pair. Hence the fixed \(P\) pairing between the two classes is at most 14. Each edge across different hosts then costs at least \(40-14=26\) deficit, so each high has at most one such edge. Vertices assigned to one host form a clique with a matching possibly deleted, the missing pairs being exactly repeated petal supports. Each such group has at least 38 vertices because the high degree is at least 38 and at most one neighbor lies outside the group. There are at most two groups among the 98 highs. There cannot be just one: each high would have at least 96 high neighbors. Hence there are exactly two.

## The smaller host is a homogeneous clique

Let its size be \(m\le49\), so \(m\ge38\). Each of its highs has at most \(m\) high neighbors, thus \(k\ge58-m\) and equality-class size at least \(77-m\). For \(38\le m\le49\), two such classes cannot fit. All highs in the smaller host therefore have exactly the same \(P\) vector.

Assume this group has \(t>0\) twin (parallel-support) pairs. A twin pair has identical high neighborhoods; neither twin has an external high neighbor because such a neighbor would have two cross-group edges. So a twin has mixed degree \(60-m\). As a nonedge of pairing 40 the pair has total codegree 50, with \(m-2\) common highs; hence it has \(52-m\) common lows. Each pair has eight lows that hit its first vertex but not its second.

Write \(q_s\) for the high vectors in the \(Q\) Gram. For every twin pair its average vector has norm one, and any two such averages have product one, so they all equal a single vector \(v\). A low hitting exactly one member of one pair has \(Q\)-product \(1/2\) with \(v\), and thus hits exactly one member of every pair. The directions \(q_s-v\) for ordinary (non-twin) highs are orthonormal, as are the directions \((q_{s_1}-q_{s_2})/2\) for twin pairs; these two families are orthogonal. This follows directly from the diagonal two and clique-minus-matching off-diagonals of the high block. The low's product with every direction is \(1/2\) or \(-1/2\). Its projection square is at least \((m-t)/4\ge m/8>4\), contradicting its full \(Q\) square of 4. No twins exist.

If a high in the small clique has an external high edge, its mixed degree is \(58-m\) and total deficit is at least \(26+2(58-m)>40\). Thus it has no such edge. Its mixed degree is \(k=59-m\), at most 20, forcing \(39\le m\le49\).

## Low mask contradiction

For a low touching \(r>0\) vertices of this homogeneous \(m\)-clique, let \(\alpha\) be its common \(P\) pairing to that high vector. The total deficit at any touched high, using the other \(k-1\) mixed edges, gives \(\alpha\ge2(k-1)\ge18\). In the middle-root frame the within-clique contrasts cost \(r-r^2/m\). The clique mean after removing the least-root and center parts has middle-root square
\[
J_0=1+1/m-40/53-5/27>0,
\]
and product \(r/m-\alpha/53-5/27\) with the low. This mean is orthogonal to the contrasts. The available low middle-root square equals \(B=4-38/53-5/27\).

For \(1\le r\le3\), the mean product is at most the negative number \(3/39-18/53-5/27\), the contrast term is at least \(38/39\), and \(J_0\le 1+1/39-40/53-5/27\). The resulting exact lower projection square exceeds \(B\). For \(4\le r\le m-4\), the contrast term alone is at least \(4-16/39>B\). The arithmetic replay checks both strict bounds. Therefore every nonempty hit mask has \(r\ge m-3\).

The total mixed incidence is \(mk=m(59-m)\). Every pair of highs in the clique has total codegree 52 by its pairing 40 and adjacency, and \(m-2\) other highs in common. Thus the ordered low coactivation sum is \(m(m-1)(54-m)\). But \(r\ge m-3\) on every nonempty mask gives \(\sum r(r-1)\ge(m-4)\sum r\). The replay checks the strict opposite inequality for every \(39\le m\le49\). This contradiction excludes the spectrum.
