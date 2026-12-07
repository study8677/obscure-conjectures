# A low-frame rank bound and the exclusion of smaller side ten

In the degree-41/43 row take any large ordinary bipartite base of order v≥26. The [sparse gauges](../2026-12-07-order-324-41-43-joint-four-mark-budget/PROOF.md) give each low at most four signed unit marks, with incidence-space projection z−(S/v)σ, where S=z·σ and σ is alternating. A site of base degree at least four cannot have a negative mark, since the negative mark would require all its neighbors positively marked in addition to itself.

## Bound on pair co-marks

For two same-side sites i,j, every low with positive marks at both has inner product at least 2−8/v with the incidence-space projection of e_i+e_j, by |S|≤4. This testing vector has squared norm 2−4/v. If M lows have those two marks, the squared norm of their full sum is at most 4M+M(M−1)=M(M+3), since distinct lows have inner product zero or one. Its projected dot with the testing vector is at least M(2−8/v). Cauchy–Schwarz gives
`M²(2−8/v)²/(2−4/v)≤M(M+3)`.
The exact replay bounds M≤5 for v≥26, and M≤4 for v≥30: the coefficient on M² on the left exceeds 1+3/6 or 1+3/5, respectively. The rank bound v≤85 makes the numerical scope finite (or the equivalent quadratic inequalities can be checked directly).

## Rank obstruction on one side

The signed weighted degree, the base degree plus the signed count of low marks at a site, takes two constant values k and 45−k on the two sides: their sum on each base edge is 45 by adding its high-induced degree and all its low neighbor bits. Let K be the value on one of the sides and choose n≥7 sites there of degree at least four. Contrast vectors supported on those n sites and summing to zero are in the incidence span and perpendicular to P, whose base coordinates are constant on that side. The frame F has positive eigenvalues 45,41,9 with multiplicities 1,5,78; the 45 direction is P. Consequently the compression of F−9I to these contrasts has rank at most five.

Meanwhile its form on the contrast space is the compression of (K−9)I+C, where C has zero diagonal and off-diagonal entries equal to the counts of co-marks at the selected sites. The gauge offsets vanish in the form on the contrasts. On these sites all marks are positive, so squares and signed marks coincide on the raw frame diagonal. Let c bound the off-diagonal counts (four or five as above), and set D=C−(c/2)(J−I) on the n coordinates, where J is the all-ones matrix. All entries off the diagonal of D have absolute value at most c/2, and its diagonal is zero. On the contrast subspace the compression of F−9I now takes the form (K−9−c/2)I plus the compression of D. Its kernel has dimension at least n−6. On this kernel the compressed D has eigenvalue −(K−9−c/2). The squared Frobenius norm of an orthogonal compression is bounded by that of D itself (extend an orthonormal basis of the subspace and sum the squared entries in the resulting coordinates). Therefore
`(n−6)(K−9−c/2)²≤n(n−1)c²/4`.
This applies to any chosen n safe sites on either side, not only to an entire side.

## The two ten-site shapes

The [side-size screen](../2026-12-07-order-324-41-43-host-side-ten/PROOF.md) requires that if the smaller side has ten sites then the larger side has s=24 or 25, and the host contains all 172 highs with six modes above 9. There must be exactly six smaller-side sites of degree above nine: at most five would give total degree at most 5s+5·9≤170, and seven are excluded by the mode budget. By the zero Schur-diagonal argument, all other smaller-side sites have degree at most eight. At least one of these four has degree at least four since otherwise the edge count is bounded by 6s+4·3≤162. Thus the smaller side has at least seven sites of degree at least four. Some hub has degree at least 24, since if all six had at most 23 the edge count would be at most 6·23+4·8=170. Its marks cannot be negative, so the common weighted value K is at least 24.

Use seven safe sites and c=4 (the base order is 34 or 35). The rank inequality would give (K−9−2)²≤7·6·4=168. But K≥24 makes the left-hand side at least 13²=169. Both size-ten host shapes are therefore impossible, and every large base in the row has smaller side at most nine.
