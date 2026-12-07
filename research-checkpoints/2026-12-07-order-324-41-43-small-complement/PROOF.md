# A high component of order at most 28 cannot have rank at most eight in the 41/43 row

The [minimum high degree bound](../2026-12-07-five-spectral-rows-high-minimum-degree/PROOF.md) implies that any high component in the order-324 degree-41/43 rank-five row has minimum graph degree at least 24. Suppose its order is m≤28 and its Gram rank r≤8. Then (25≤m≤28).

Let A denote the adjacency matrix of the complement of this high component. Its maximum degree is at most (m-25). The high Gram block is
[
G=I+J-A,
]
where J is the all-ones matrix and (G) is PSD of rank r. On the subspace orthogonal to the all-ones vector, (A-I) is nonpositive. It follows that (A-I) has positive index at most one: any two-dimensional positive subspace would meet that codimension-one subspace. Also the intersection (ker Gcap{f1}^{perp}) has dimension at least (m-r-1), and there (Ax=x). Thus the multiplicity of eigenvalue one of A is at least (m-9).

Here is an upper bound on that multiplicity. If the complement graph has no induced three-vertex path, every connected component is a clique: otherwise a shortest path between a nonadjacent pair gives an induced three-vertex path. A clique contributes one eigenvalue equal to one only if it is an edge. Thus this case has multiplicity at most (lfloor m/2
floor).

Otherwise choose an induced three-vertex path P. Its all-ones vector on the three vertices gives strictly positive quadratic form for (A-I) (edge contribution four, norm squared three). Its closed neighborhood has size t at most (3Delta-1), since the three vertices have total degree at most (3Delta) and the two internal edges contribute four to that total, where (Delta=m-25) is the degree upper bound. Outside this closed neighborhood there can be neither an induced three-vertex path nor a triangle: either would give a second strictly positive direction for (A-I), supported with no cross edges to the first. Therefore the graph outside is a union of isolated vertices and edges. The complement's one-eigenspace, intersected with the subspace supported outside the closed neighborhood, projects injectively into the one-eigenspace of that induced graph. Thus its dimension is at most
[
 t+leftlfloor(m-t)/2
ight
floor.
]
When m=25,26 the induced-path case is impossible because (Delta≤1). When m=27,28 this upper bound is at most 16,18 respectively by (t≤3(m-25)-1). In every case it is strictly below (m-9), contradiction.

Thus an exceptional high component with rank at most eight, if present, must have at least 29 highs; in particular the cases with an independent upper bound of 28 cannot occur. This does not exclude the full spectral row.
