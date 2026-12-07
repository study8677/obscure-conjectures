# Excluding a nine-vertex smaller side in the 42/43 row

In this rank-five row there are 136 low vertices of degree 42 and 188 high vertices of degree 43. Set Q=45I−L; its positive eigenvalues are 45, 36 (five times) and 13 (43 times), giving a 49-dimensional positive Gram ambient space. A low Gram vector has norm squared 3. Let B be the [forced large bipartite base](../2026-12-07-order-324-42-43-large-bipartite-base/PROOF.md), with sides X,Y of sizes s, t=9, base order v=s+t and N edges. Its signless Laplacian has at most six eigenvalues above 13, so no side can contain seven vertices of degree above 13. By the [previous parity proof](../2026-12-07-order-324-42-43-host-side-nine/PROOF.md), all high-induced degrees are even and hence base degrees in B have common parity. When six vertices on Y have degree above 13, the others cannot have degree exactly 13 by the zero Schur-diagonal argument there.

## Initial shape screen and the cases s=26,27

The [projection budget](../2026-12-07-order-324-42-43-petal-rank-bound/PROOF.md) gives B cost st/v. The j=188−N outside high vertices have cost at least j/24 by the residual rank and efficiency reasoning in the large-base proof. If j>0 they further cost at least j/(2+min(42,2 floor((j−1)/2))), since no outside high-induced degree exceeds j−1 or 43, and all are even. The sum of the larger outside lower bound and st/v must be at most 324/45. Enumerate v−1≤N≤min(188,st), incorporating common parity and the bound of six degrees above 13, with remaining degree 13 disallowed when there are six. The exact replay leaves only s=26 through 36, even base degrees, and N=188. In particular all high vertices are the edges of B.

If s=26 or 27, the nine-vertex side has even degrees at most 26. Exactly six exceed 13, since otherwise N≤5·26+4·12=178. Their total degree is at least 188−3·12=152, hence their total shortfall from 156 is at most four. At most two hubs are deficient (degree 22 or 24 instead of 26). Some remaining vertex w has degree 12, since otherwise total degree is at most 186.

Eliminate the six positive hub coordinates from the signless Laplacian minus 13I as before. On the coordinate w and the indicator of its 12 neighbors the Schur complement has entries −1, 12 and −B₀. For each hub j write d_j for its degree and c_j for the number of missing edges from it to these 12 neighbors, so c_j≤27−d_j. Each neighbor sees w and all six hubs except its missing ones. Its even degree is therefore at least eight minus twice its number of missing hub edges. Thus
B₀ ≤ 60 + Σ_j [2c_j + (12−c_j)²/(d_j−13)].
For d_j=26 the term is at most 147/13; for d_j=22 or 24 it is at most 16, checked over the indicated finite ranges. Hence B₀≤60+4·147/13+2·16<144. A negative semidefinite Schur complement needs B₀≥144. This eliminates s=26 and 27.

## If no low has three marked sites

By the [sparse potential bound](../2026-12-07-order-324-42-43-sparse-low-cuts/PROOF.md), the projection of each low into the incidence span is y=z−(S/v)σ, where σ is +1 on X and −1 on Y, z has at most three nonzero ±1 entries, and S is the sum of z over X minus the sum over Y. The bit against base edge uv equals z_u+z_v. A negative mark can meet only positive marks. All base degrees are positive and even, so a negative mark requires at least two positive marks. Consequently if no low has three marks, every mark is nonnegative.

The base degree plus the sum of the low marks at a base vertex gives an integer weighted degree. On each base edge the weighted degrees sum to 45 by the degree-43 high-vertex equation. Connectedness gives a constant k on X and 45−k on Y. Total marks (s−9)k+29 are at most 272, so s≥28 implies k≤12. The Y marks total at least 9·33−188=109.

Embed the incidence space in the full base coordinate space by adjoining the missing direction σ, with zero action of the frame on that direction. On the nine Y coordinate axes the frame trace is at most the sum of the nine largest eigenvalues, 45+5·36+3·13=264: diagonalize and sum the eigenvector projection weights of the axes. The high vectors contribute 188. Each low mark on Y contributes a square at least 1−4/v, since its coordinate before gauge shift is 1 and |S|≤2. Thus the trace is at least 188+109(1−4/37)>264, a contradiction.

## If a low has three marked sites

For a three-site low let A and B' be its sums of z over X and Y. Its S=A−B' is odd and nonzero. Its residual vector perpendicular to the incidence span has squared norm S²/v. For any two such lows the residual inner product must equal SS'/v: the difference is integral (from the complete and projected inner products), while its absolute value is at most 18/v<1 by Cauchy–Schwarz. Thus all three-site residuals are S/sqrt(v) times one common unit vector w.

Let P be the sum of all graph Gram vectors divided by 45. Its squared norm is 324/45 and its dot with every vertex vector is 1. The incidence-space projection of P has coordinates t/v on X and s/v on Y. Put ξ=t/v+⟨P,w⟩/sqrt(v). The three-site dot equation is ξ A+(1−ξ)B'=1. Enumerating three signed marks, with each negative mark requiring a positive mark on the opposite side, gives ξ∈{0,1/3,2/3,1}. Identify w with the unit missing direction σ/sqrt(v). The enlarged projection of P then has coordinates ξ and 1−ξ, so s ξ²+9(1−ξ)²≤324/45. With s≥28, the only possibility is s=28, v=37, ξ=1/3, with (A,B')=(3,0) or (−1,2). Both have |S|=3.

Every low's projection to the enlarged space is now exactly its integer mark vector z. For the three-site lows this was just proved. For a low with m≤2, let a be the w-coordinate of its residual. Dotting with one of the three-site lows shows that S'(a/sqrt(37)−S/37) is an integer, where |S'|=3. Its absolute value is at most
(3/sqrt(37)) sqrt(3−m+S²/37) + 3|S|/37.
For m=0 this is sqrt(27/37)<1. For m=1 or 2, the square root after the prefactor is less than 3/2, the prefactor less than 1/2, and the last term at most 6/37<1/4. Hence the integer is zero and a=S/sqrt(37), as claimed.

Let P' be the rest of P outside the enlarged space. Its squared norm is 324/45−(28+36)/9=4/45. A low with m marks has remaining squared norm 3−m and remaining dot with P' equal to 1−(A+2B')/3. Cauchy–Schwarz gives 5(3−A−2B')²≤4(3−m). Thus m=0 is impossible, m=1 requires its single positive mark on Y, and m=2 requires one positive mark on each side.

Write n₁,n₂ for these one- and two-site counts and n_B for the three-site type (−1,2). The sum of the remaining low vectors is 45P'; high vectors have no remaining part. Its dot with P' gives 45·(4/45)=n₁/3, hence n₁=12. Summing the Y coordinates of the enlarged projection of 45P gives 270=188+n₁+n₂+2n_B, hence n₂≤70. The residual frame trace is exactly 2n₁+n₂≤94. Its space has dimension 49−37=12 within the positive Gram ambient space, whose least eigenvalue is 13; its trace is at least 156. This contradiction finishes the exclusion of a nine-vertex side.
