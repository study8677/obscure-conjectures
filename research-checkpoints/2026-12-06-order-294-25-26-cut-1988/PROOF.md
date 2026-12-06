# The mixed cut has at most 1988 edges

Use the [order-294 spectrum and root coordinates](../2026-12-06-order-294-25-26-minimum-mixed/PROOF.md). There are H=122 high and L=172 low vertices, and let C count the edges joining them. Write k_i for each high's mixed degree and h_j for each low's high-neighbor count. Every k_i is even, so C is even. For low parity, put Q=28I−Laplacian. The cubic is Q³−32Q²+175Q=6J: its eigenvalue is zero at 0,7,25 and is 1764 at the all-ones eigenvector of Q. At low vertex j its Q diagonal is three, (Q²)jj=34, and (Q³)jj=252−h_j+2T_j, with T_j its incident triangle count. The cubic gives 2T_j=317+h_j, so h_j is odd.

Let x be the high indicator minus its mean. Its squared length is 122·172/294, its Laplacian energy is C, and the Laplacian times x has entries k_i on highs and −h_j on lows. Every nonzero Laplacian eigenvalue lies in [3,28], so the squared norm of the latter vector is at most 31C−84·122·172/294, by (λ−3)(28−λ)≥0 on the orthogonal complement of the constants. On the other hand even k_i and odd h_j give the exact sum-of-squares identity
`Σk_i² + Σh_j² = 58C − (288·122+143·172) + E`,
where E is the sum of (k_i−16)(k_i−18) and (h_j−11)(h_j−13). Every term in E is nonnegative, and any positive term is at least eight.

Thus 27C+E≤288·122+143·172−84·122·172/294. With C even, this gives C≤1990. At equality there is less than eight of slack, so E=0. This forces precisely 19 highs of mixed degree 18 (the other 103 have degree 16 in the cut) and precisely 49 lows of mixed degree 13 (the other 123 have degree 11 in the cut). Even just below equality the residual budget explicitly bounds how many vertices can deviate from these four degrees. 

## The equality profile at 1990 is impossible

Assume C=1990 and form w=(Laplacian−3I)(Laplacian−28I)x. Only the eigenspace for eigenvalue 21 survives. In fact
`||w||² = 126·(31C−84||x||²−||Laplacian x||²)=126·46/7=828`,
using that (21−3)(28−21)=126.

At any of the 19 highs with k_i=18, there are eight high neighbors, all whose k values are at most 18, and 18 low neighbors, all whose h values are at least 11. The entry of Laplacian squared times x is therefore at least 26·18−8·18+18·11=522. The entry of w there is at least 522−31·18+84·(1−122/294)=92/7. Those 19 coordinates alone require squared norm at least 19·(92/7)²>828, contradiction. The cut is even, so C≤1988. This bound does not exclude the full candidate.
