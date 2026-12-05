# Complete bipartite bases in the last order-224 spectrum

Scope: the [remaining order-224 row](../2026-12-05-order-224-mixed-cut-exclusions/PROOF.md) for [§8, question 2 of Khan–Haidar](https://arxiv.org/html/2611.21670v1#S8), not an exclusion of the entire spectrum. Roots are 4,20,28 with multiplicities 5,58,160, and there are 60 vertices of degree 26 and 164 of degree 25. We exclude a number of complete-bipartite base components, in particular the only such component that could cover all 60 highs.

Suppose a component of the graph induced on the highs is the ordinary line graph of K_{p,q}, with p≤q. In the standard norm-two representation its high roots are e_i+f_j. For every low vertex the adjacency pattern within this component has entries x_i+y_j in {0,1}, by projecting its full Laplacian Gram vector to this representation. If both coordinate arrays vary, their ranges are each at least one: differences in either array are differences of integer entries in a fixed column or row. The matrix would then have range at least two. Hence the pattern selects whole rows or whole columns (and an all-zero or all-one pattern can be assigned either kind).

For a high at (i,j) write R_i and C_j for the low counts selecting row i and column j, respectively. Every high has p+q−2 high neighbors and k=28−p−q low neighbors, so R_i+C_j=k for all i,j, implying constants R and C with R+C=k. The earlier local constraints give k in {8,10,12,14}. A low that selects rows can select at most floor(25/q) rows, and a column selector at most floor(25/p) columns. Thus the number x of triangles through (i,j) with one other high and one low is at most
```
(q + floor(25/q) − 2) R + (p + floor(25/p) − 2) C.
```
Indeed the row selectors contribute (q−1)R when the other high lies in the same row, and at most (floor(25/q)−1)R when it lies in the same column; transpose for the column selectors.

The high-only triangle count e is binom(p−1,2)+binom(q−1,2). The total triangle count is 211−k/2. Writing l for the triangles with two lows, the mixed-edge codegree bound of 14 gives x+2l≤14k, while e+x+l=211−k/2. Consequently x≥422−2e−15k. The row and column selector counts can additionally be capped by the number of rows and columns. Also any two adjacent highs have codegree at most 18; subtracting the known q−2 or p−2 common highs bounds x above by (q−1)(20−q)+(p−1)(20−p). The ledger takes the minimum of these upper bounds for every shape with pq≤60. It uses the prior k=8 local-mode lists and the fact that any other high component needs at least 13 vertices, since every high has at least 12 high neighbors.

If the component uses all 60 highs, the only shape respecting the degree constraints is K_{6,10}. It requires x≥150 but allows x≤120, so it is excluded. Moreover a complete-bipartite base component that survives all checks must have its smaller side at most four. Other high-graph structures remain open.
