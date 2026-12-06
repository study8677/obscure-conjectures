# The order-325 rank-three row with a single high vertex

Consider degrees 71 and 72, roots 5,65,74 with multiplicities 3,77,244, and a single high (the [previous residual roster](../2026-12-06-orders-324-325-rank-two-closed/PROOF.md)). For the Laplacian \(L\), let \(W=5(L-65I)(L-74I)-74J\), a positive semidefinite Gram of rank three supported on the eigenvalue-five space. Its entries are congruent to 1 modulo 5, and the projector diagonals are 191 at lows and 216 at the high. Write \(z\) for the high vector, and \(f_u\) for the Gram vectors of its low neighbors.

Cauchy's inequality gives each \(\langle z,f_u\rangle\le\lfloor\sqrt{191\cdot216}\rfloor=203\). Its residue then lowers the cap to 201. But \(LW=5W\) gives
\[
\sum_{u\sim z} f_u=(72-5)z = 67z.
\]
This follows either by factoring \(W\), or by taking each coordinate in its eigenvalue-five space. Taking the product with \(z\), the sum of the 72 neighbor products is \(67\cdot216=72\cdot201\). Every one therefore equals 201.

Project the low neighbors onto the orthogonal complement of \(z\). All the residuals \(g_u=f_u-(201/216)z\) have square \(95/24\), and their sum is zero by the vector equation. They live in a space of dimension at most two. For any two neighbors, their unprojected product lies within \(95/24\) of \(201^2/216\), and is 1 modulo 5. This leaves just 186 or 191, with 191 equivalent to identical vectors. Distinct residuals thus have product \(-25/24\). For any \(k=1,2,3\) distinct residuals, their Gram would be \(5I-(25/24)J\), positive definite since \(5-25k/24>0\). There cannot be three distinct residuals in dimension at most two. The remaining one or two distinct vectors are linearly independent and cannot sum to zero with their positive multiplicities. Contradiction.
