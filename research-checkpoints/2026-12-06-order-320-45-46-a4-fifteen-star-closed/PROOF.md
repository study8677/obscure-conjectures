# Low-neighbor projection test for the size-fifteen star

Use the [equality-class roster](../2026-12-06-order-320-45-46-a4-fifteen-star-roster/PROOF.md). Its finite list describes class sizes \(s_i\) and the high \(P\)-Gram \(A\). For each star, every high has 32 low neighbors and the high clique consists of 15 vertices. Within each class all \(P\)-vectors coincide. Reuse the least-root, middle-root and center decomposition of the \(Q=48I-L\) frame from the [size-thirteen exclusion](../2026-12-06-order-320-45-46-a4-no-thirteen-star/PROOF.md). In the frame, \(P\) equals 36 times the least-root Gram, and each low has squared norms \(2/3,\ 3-3/20-2/3,\ 3/20\) in the respective spaces. Let \(a_i\) be the low's integral \(P\)-product with the class anchor, \(r_i\) the number of its hits in the class. Cauchy gives \(|a_i|\le25\). The class extra-hit deficit allowance at one high is
\[
b_i=s_i+1-\sum_{j\ne i}s_j e_{ij};
\]
therefore \(a_i\ge25-b_i\) if \(r_i>0\). For every pair of anchors, by using their difference in Cauchy's inequality,
\[
|a_i-a_j|^2\le24(56-2A_{ij}).
\]
The replay only considers masks with at least one hit, so it first bounds each product below by \(\min_j(25-b_j-\lfloor\sqrt{24(56-2A_{ij})}\rfloor)\), and uses the pair bounds with already chosen products.

The mean high vectors in the classes have least-root Gram \(U=A/36\), inner products \(a_i/36\) with the low, and middle-root Gram
\[
V=\operatorname{diag}(1/s_i)+(17/20)J-U ,
\]
with low products \(r_i/s_i-a_i/36-3/20\). Within-class contrasts are orthogonal to both the class means and other classes' contrasts, lie entirely in the middle-root space, and cost \(r_i-r_i^2/s_i\). Thus besides the center contribution, the total minimum required square is the sum of those contrast costs and the two mean projection squares. A negative or invalid null pivot in either Gram is incompatible with a realization.

For clarity, the replay uses the following linear algebra even for singular Gram matrices. Factor each Gram \(G=LDL^\top\) by exact elimination, where \(L\) is unit lower triangular and \(D\) is diagonal. A zero pivot requires all corresponding residual entries to be zero. For the prescribed products \(v\), form \(y=L^{-1}v\). For any zero pivot, \(y_i=0\) is required; otherwise there is no vector with the prescribed products. At a positive pivot its orthogonal projection costs \(y_i^2/D_i\). The computation clears denominators in each row of this triangular solve, then uses an exact common integer scale for the cumulative square costs, contrasts and budgets. Nonnegative costs allow pruning after each class. This enumerates the surviving nonzero-hit pairs \((r,a)\) without floating arithmetic. All classes are considered in roster order.

For a survivor, let \(q\) be the total required projection square, including the center. For any fixed labeled hit set there is a unique projection into the indicated subspaces (including all star contrasts). If there are \(f\) lows with that same projection and products, their sum has square at least \(f^2q\) but at most \(3f+f(f-1)\), since \(Q_{ll}=3\) and \(Q_{lm}\le1\) for distinct lows. The type capacity is therefore \(\min(260,\lfloor 2/(q-1)\rfloor)\prod_i\binom{s_i}{r_i}\) when \(q>1\), and \(260\prod_i\binom{s_i}{r_i}\) otherwise.

A nonnegative integer population \(x\) of these types must have total at most 260 and meet each star incidence equality. Class \(i\) has \(32s_i\) hits and \(25s_i(s_i-1)\) ordered coactivations in one class; across \(i,j\) there are \((A_{ij}-3)s_i s_j\) coactivations. Indeed, for two adjacent highs their total codegree is \(P_{ij}+10\), including exactly thirteen other highs of the star. Class mixed deficits obey \(\sum_x r_i(25-a_i)x\le s_i b_i\).

The strengthened ledger additionally uses these necessary conditions. For a low not adjacent to a vertex of class \(i\), its codegree with that high is \(a_i+6\) and includes all \(r=\sum_j r_j\) high hits. This gives \(a_i\ge r-6\) if \(r_i<s_i\). A hit vertex has codegree \(a_i+9\), at most \(r-1\) high hits and at most 31 lows (the incident low itself is not its own neighbor), giving \(a_i\le r+21\) if \(r_i>0\). In particular each low has \(a_i\ge-6\): non-hits satisfy this by nonnegative codegree and hits satisfy the deficit lower bound. Finally, \(QP=44P\) because \(P\) is supported on the eigenvalue-four space of \(L\). Expanding the product at a high in class \(i\) against a class \(j\) anchor gives
\[
\sum_x r_i a_j x=s_i\left(43A_{ij}-\sum_k s_k A_{kj}\right).
\]
Indeed the high block of \(Q\) in the star is \(I+J\) and different stars have no high edges. Lows with no star hit contribute zero. These conditions only remove impossible modes or add exact equalities, never assume exhaustion of the low vertices by incident masks.

Each listed exclusion either has no allowed column, an invalid Gram, or exact integer multipliers \(u\) on the equalities \(Ex=e\) and nonnegative \(v\) on the upper bounds \(Gx\le g\). On the coordinate box \(0\le x_i\le C_i\) the minimum of \((uE+vG)x\) is \(\sum_i C_i\min(0,(uE+vG)_i)\), and the checker certifies that it exceeds \(ue+vg\). Thus the statement uses no optimization library or unchecked numerical decision.

The replay checks all 421 entries in the complete local roster and excludes them. Thus there is no size-fifteen star in the stated spectrum. The earlier exclusions of sizes eleven and thirteen imply every star has at least fifteen highs, and four stars partition exactly sixty highs. Therefore all four would have size fifteen, a contradiction.
