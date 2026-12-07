# The six-side case forces weighted degree fourteen

Use the [six-side reduction](../2026-12-07-order-324-42-43-six-side-two-marks/PROOF.md), so t=6, s≥22, v=s+6, base degrees are even, and all marks are positive, at most two per low. There are 136 lows and 188 highs. Write k for the weighted degree on X (the larger side) and 45−k for that on Y. Let M_X=sk−N, M_Y=270−6k−N, and M=M_X+M_Y be the respective mark counts. Here N is the number of host edges.

## Residual trace and the degree cap

Write a for the number of one-mark lows, b_X and b_Y for the numbers of two-mark lows marked twice on X or twice on Y, and S for each low's signed sum (number of X marks minus Y marks). Then the sum of S² over the lows is a+4(b_X+b_Y). Since marks are positive and the Y pair multiplicity is at most two, b_X≤⌊M_X/2⌋ and b_Y≤min(30,⌊M_Y/2⌋). Counting a+2(b_X+b_Y)≤M gives
`a+4(b_X+b_Y) ≤ M+2(⌊M_X/2⌋+min(30,⌊M_Y/2⌋)) ≤ 2M ≤ 544`.
The Y-pair bound follows by the same calculation as the [eight-side proof](../2026-12-07-order-324-42-43-host-side-seven/PROOF.md): identical pairs give equal host projections of squared norm 2−4/v, hence residual squared norm 1+4/v and pairwise dot at most −1+4/v. Three such residuals would have negative squared sum since v≥28.

The trace on the host incidence span is 2N+M−(a+4(b_X+b_Y))/v. Subtract it from the total trace 784. The orthogonal complement in the 49-dimensional positive ambient space has dimension 50−v. The residual squared norm of P there is D=36/5−6s/v, since its host projection is 6/v on X and s/v on Y. On this complement the trace is at least 13(50−v)+(40/9)D, by compressing the lower bound F≥13I+32proj_P. It follows that
`(s−6)(k−13) ≤ 20+(a+4(b_X+b_Y))/v−(40/9)D`.
With v≥28, even the coarser substitution a+4(b_X+b_Y)≤544 makes the right-hand side less than 29: substitute s=v−6 and multiply by 9v. Since s−6≥16, k≥15 is impossible.

## Degree thirteen is impossible

For a unit X contrast between any two distinct sites, the frame Rayleigh quotient is k minus their co-mark multiplicity. The signed gauge offsets vanish on the contrast; the frame diagonal before gauge subtraction equals k on X, and the raw off-diagonals are co-mark counts. The quotient is at least 13. Hence if k=13 no low has two X marks, so M_X≤136. But N≤6s implies M_X≥7s≥154, a contradiction. Consequently k=14. The exact shape replay additionally uses the tighter upper bound on a+4(b_X+b_Y) above and leaves 53 possible (s,N) pairs with 22≤s≤31.

## A partition into at most six groups

With k=14 the same pair Rayleigh quotient gives X co-mark multiplicities c_ij∈{0,1}. Let E be the orthogonal projector on the 36-eigenspace of F, of dimension five. Since X contrasts are perpendicular to P, F−13I acts there in quadratic form as 23E. Use the X site projection points u_i=E(e_i−1_X/s), with e_i the site coordinate vector and 1_X the all-ones vector on X. For distinct i,j, the squared distance ||u_i−u_j||² equals 2(1−c_ij)/23. It is zero precisely when the sites have a common two-X-mark low. Thus the co-mark matrix is exactly the disjoint union of cliques on groups of equal u_i; every two different group points have squared distance 2/23. Equidistant distinct points in a five-dimensional space number at most six: subtract one point and take the Gram matrix of the differences, whose diagonal is 2/23 and off-diagonal 1/23, hence full rank. Each site can have at most 14−d_B(i)≤12 marks, including one for each other site in its group. Thus a group has size at most 13, so there are at least two groups. This does not yet exclude t=6.
