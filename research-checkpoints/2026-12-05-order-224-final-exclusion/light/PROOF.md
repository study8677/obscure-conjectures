# Exclusion of all-light base components

This checkpoint concerns [§8, question 2](https://arxiv.org/html/2611.21670v1#S8) of Khan–Haidar, in the remaining order-224 row: degrees 25 and 26, 60 highs, positive roots 4,20,28 with multiplicities 5,58,160. We exclude a high component with a generalized-line representation **all** of whose base host weights are at most eight.

The [earlier local check](../../../2026-12-05-order-224-mixed-cut-exclusions/PROOF.md) gives even high mixed degree k in {8,10,12,14}, total triangles 211−k/2 at a high, mixed-edge codegree at most 14 and low-edge codegree at most 12. (For the last bound apply the low diagonal 15/2 of the least-root projector and its edge subtraction 9/2.) A low has even mixed degree by the triangle parity formula 135+k_low/2, hence at most 24 high neighbours in total.

An attached high at a host of weight at most eight would have at most six high neighbours, impossible. So every host weight is its ordinary degree. Adjacent hosts u,v of degrees d_u,d_v give k=28−d_u−d_v. With weights at most eight the only pairs are 7–7,6–8,8–8. In particular each connected component of the base has uniform parity. For a marked high edge, the high-only triangle count e is at most binom(d_u−1,2)+binom(d_v−1,2)+min(d_u−1,d_v−1), the last term counting possible crossing ordinary triangles. For a bipartite base the last term is zero. The number c of triangles with one other high and a low is at least 2(211−k/2−e)−14k by the mixed-edge budget. In all cases this is at least k(d_u+d_v−4), and for a bipartite 6–8 edge it is at least 150 with k=14.

A low selector in the incidence embedding has potentials x_i on the base hosts with x_i+x_j equal to zero or one on each edge. If it selects a high edge uv, its contribution at that edge to c is d'_u+d'_v−2, where d'_i denotes the selected degree at the host. We compare these contributions with the required count.

## Bipartite bases

The odd case is 7-regular, with equal parts of size seven or eight since there are at most 60 high edges in total. It would account for 49 or 56 highs, leaving 11 or 4 highs respectively, too few for any additional high component because its minimum degree is 12.

In the even case a base with all degrees eight would already give at least 64 highs. Otherwise consider a 6–8 edge uv, with u of degree six. Fix a low selecting uv. Let V' be the selected neighbours of u and U' the selected neighbours of v, with sizes b≤6 and a≤8 respectively. The potentials on U' are all equal to x_u, and those on V' all equal to x_v. Every base edge between U' and V' must therefore be selected. Each vertex of V' has base degree eight, and the part containing U' has at most ten vertices (minimum degree six and at most 60 edges). Thus at least b(8+a−10) edges are selected. If a+b≥13, the three possible pairs force at least 30 selected edges, contrary to the low-degree cap. So every low contributes at most ten triangles at uv, insufficient for the required 150 over 14 incidences.

## Nonbipartite bases

The high roots span the base coordinates: an orthogonal vector has opposite values at the endpoints of every ordinary edge, hence is zero by the connected odd cycle. Thus a low's projected potentials have squared norm at most three in these coordinates. Integrality of edge sums and the odd cycle make them all integers or all genuinely half-integers.

For integer potentials a negative coordinate would force every neighbour positive (at least six), violating the norm bound. All nonzero coordinates are one and form an independent set of size at most three. Each selected edge has one endpoint in that support, so it has at most max(d_u,d_v)−1+2 other selected adjacent highs, strictly below d_u+d_v−4 for each allowed degree pair.

For half-integers there are at most twelve hosts, all potentials ±1/2 (any absolute value at least 3/2 would already exceed the norm bound as there are at least eight hosts). Negative hosts form an independent set. Write M for the number of base edges, T for the degree sum on negative hosts, and m=M−T for the selected edges, namely all edges among positive hosts. If a positive host i loses a_i negative neighbours, its selected degree is d_i−a_i. Over selected edges, the difference between the required per-incidence sum of d_u+d_v−4 and the actual selector contribution sum is
```
sum_{i positive} a_i (d_i−a_i) − 2m.
```

For an odd nonbipartite base all degrees are seven. In the half-integer case the number b of hosts is 8,10,12. For r negative hosts a_i≤r and sum a_i=7r. The selector's total contribution is sum (7−a_i)(6−a_i) over the positives, at most 42b−133r+7r². The ledger shows this is strictly below 10m for b=10 or 12 with 0<m≤24. For b=8 the base is K8; a selecting half pattern must omit one vertex and selects a K7. Its contribution equals 10m. Two such lows would share at least 15 high neighbours, exceeding the low-edge cap 12 (and the nonedge cap is smaller). Hence at most one such selector exists. The integer selectors are strictly below the required average and this one selector cannot supply the mixed degrees, also excluding b=8.

For an even nonbipartite base with half-integer potentials let r6,r8 be the counts of negative hosts of degrees six and eight, and r=r6+r8. There are b=9..12 hosts, at least six of degree eight (each degree-six vertex needs six degree-eight neighbours, or all vertices are of degree eight). Every negative has only positive neighbours, so the counts satisfy the elementary inequalities in the ledger. If a positive vertex is adjacent to a degree-six negative then its degree is eight and its selected degree is at least 8−r; for neighbours of degree-eight negatives the lower bound is 6−r. Therefore the first term in the difference above is at least (8−r)·6r6+(6−r)·8r8. The arithmetic ledger checks this is strictly greater than 2m whenever 0<m≤24. Summing over the selectors contradicts the required contribution at every selected incidence. There must be some selected incidence since each high has mixed degree at least eight.

This excludes all-light connected high components. It does not exclude a component containing both heavy hosts and light–light ordinary edges.
