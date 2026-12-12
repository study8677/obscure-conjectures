# A 16-vertex counterexample to the diameter-five tree prediction

**Theorem.** Some simple connected graph of order 16 and diameter 5 has Wiener index 390. Every tree of order 16 and diameter 5 has Wiener index at most 388, and a tree attains 388.

This refutes the finite-range prediction in [Section 1 of Cambie–Jooken–Nadjafi-Arani](https://arxiv.org/html/2611.41641v1#S1): for diameter 5 and orders 6 through 20 except 11, a graph maximizing the Wiener index can be chosen to be a tree. It does not refute their separately numbered asymptotic Conjecture 1 or their prediction for orders above 20. The Wiener index $W$ sums shortest-path distances over unordered pairs of distinct vertices.

## 1. The 16-vertex witness

From an apex $o$, draw three internally disjoint paths, each of length 5, and join their far endpoints by a triangle. There are $1+3\cdot5=16$ vertices and 18 edges. The depth of a non-apex point is its distance along its spoke from $o$, an integer in $\{1,2,3,4,5\}$.

For a point of depth $t$, the distance from $o$ is $t$. Any simple path from $o$ not starting along that point's spoke must reach the spoke through its far endpoint, at a cost at least $5+1+(5-t)=11-t>t$. A shortest path may be taken simple, since repeated vertices permit deletion of a closed subwalk.

Two distinct points of depths $s,t$ on one spoke have distance $|s-t|$. The direct interval realizes it. A simple path avoiding the direct interval must go around via the two ends of that spoke, crossing a full other spoke and at least one triangle edge. Its length is at least $11-|s-t|>|s-t|$.

Two points of depths $s,t$ on different spokes have distance
$$
\min(s+t,\;11-s-t).
$$
The two candidate routes go via the apex and via the direct triangle edge, respectively. Any path via the apex has length at least $s+t$, by the apex-distance result. Any apex-avoiding path costs at least $(5-s)+1+(5-t)$, because it has to leave the first spoke and enter the second at their respective far endpoints and use at least one intervening edge. This proves the distance formula. The displayed minimum is at most 5 for every integer $2\le s+t\le10$. The within-spoke distances are at most 4, and the apex is at distance 5 from the far endpoints. The diameter is exactly 5.

The pairs containing $o$ contribute $3(1+2+3+4+5)=45$. Distinct pairs on the same spoke contribute $3(4+2\cdot3+3\cdot2+4)=60$. For two fixed different spokes, the sums $s+t=2,\ldots,10$ have multiplicities $(1,2,3,4,5,4,3,2,1)$ and corresponding distances $(2,3,4,5,5,4,3,2,1)$. Their scalar product is 95. The three unordered pairs of spokes give $W=45+60+3\cdot95=390$.

## 2. The sharp tree bound

In any diameter-five tree $T$ on 16 vertices, choose a diametral path $v_0,v_1,\ldots,v_5$. Delete the middle edge $v_2v_3$ to obtain two components of orders $x,y$ with roots $v_2,v_3$ and $x+y=16$. Any vertex on the first side at distance at least three from $v_2$ would have distance at least six from $v_5$: its unique path crosses the middle edge and then follows the two edges from $v_3$ to $v_5$. The symmetric argument on the other side uses $v_0$. Both rooted components therefore have depth at most two. Each contains a depth-two vertex, from the selected path.

Each child of a root determines a branch consisting of itself and its leaves. Let $B$ be the list of all branch sizes on both sides, counted with multiplicity, and let $p$ be the number of branches. Their sizes sum to $x-1$ and $y-1$ on the individual sides, and hence to 14 in all. There are $14-p$ depth-two leaves.

For a tree, each edge contributes to the path of precisely those vertex pairs separated by its removal. Summing the product of the component sizes over all edges counts each pair once for every edge on its unique path, giving $W(T)$. The middle edge contributes $xy$. Each depth-two leaf edge contributes 15. The edge from a root to a branch of size $b$ contributes $b(16-b)$. Thus
$$
W(T)
=xy+15(14-p)+\sum_{b\in B}b(16-b)
=434+xy-\sum_{b\in B}(15+b^2).
$$
For every integer $b\ge1$,
$$
4(15+b^2)-31b=(b-4)(4b-15)\ge0.
$$
For $b\le3$ both factors are negative; for $b\ge4$ both are nonnegative. Integrality then gives $\sum_{b\in B}(15+b^2)\ge\lceil31\cdot14/4\rceil=109$.

If $x\ne8$, then $xy=64-(x-8)^2\le63$, so $W(T)\le434+63-109=388$. If $x=y=8$, the branches on each side sum to seven. Applying the same inequality separately on each side gives a cost of at least $\lceil31\cdot7/4\rceil=55$ per side. Then $W(T)\le434+64-110=388$ as well.

For equality, use a middle edge with two branches of sizes 3 and 4 at each root. Each branch is a child of the root with the requisite number of leaves. The resulting tree has order 16 and diameter 5: every path is at most five edges and opposite depth-two leaves attain five. The total cost in the displayed formula is $2(24+31)=110$, so $W(T)=388$.

Thus the graph in Section 1 has strictly greater Wiener index than every diameter-five tree of order 16. This is enough to refute the asserted existence of a tree maximizer without finding the exact all-graph maximum.

## 3. Verification scope

[Statement.lean](Statement.lean) states the actual shortest-walk metric and Wiener sum, and proves a strict comparison against every 16-vertex simple connected acyclic diameter-five graph. Here acyclicity is expressed by the equivalent condition that removing any edge disconnects its endpoints. If they remain joined, a shortest avoiding path is simple and forms a cycle together with the removed edge; conversely a cycle provides an avoiding path for each of its edges. Lean proves the equivalence between this characterization and the edge-cut form used internally.

The formal tree-center argument starts with an exact shortest walk of length five. It bounds the numerical tree sum using a branch assignment and a pointwise route bound, including the exact diagonal correction. No subtree profile is postulated. For the finite witness, edge Lipschitz inequalities and a distance-decreasing next step certify lower bounds and attaining walks for all distances. [TreeAttainment.lean](TreeAttainment.lean) certifies the equality tree at 388, including a cut at every edge.

[The Python checker](scripts/verify.py) independently compares BFS and Floyd–Warshall on the witness, checks its distances on all 256 ordered pairs and its histogram on 120 unordered pairs, and constructs 1,664 ordered side-partition shapes for diameter-five trees of order 16. It runs BFS on each shape and checks the maximum 388 and the center-edge formula. The reduction to side partitions is proved in Section 2. The exploratory C++ search is not part of the proof.
