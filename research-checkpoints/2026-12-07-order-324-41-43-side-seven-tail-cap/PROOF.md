# The large-s tail of the size-seven bases is impossible

Use the degree-41/43 row with 172 highs, 152 lows and positive frame eigenvalues 45,41,9. Let a large ordinary bipartite base have smaller side seven and larger side s≥70; v=s+7≤85 by the incidence rank. Its cost is 7s/v, so the residual squared norm of P is D=36/5−7s/v. The exact inequalities for 70≤s≤78 give D<6/7.

Every outside high component costs at least 1/2 by the Gram-sum bound m/(m+1); therefore there is at most one. If one existed with at least six vertices it would cost at least 6/7, impossible. Hence this base contains at least 167 highs. On the larger side there must be at least two sites of degree at least three, since otherwise the edge count would be at most 2s+5≤161.

Use the [joint four-mark gauges](../2026-12-07-order-324-41-43-joint-four-mark-budget/PROOF.md). For any low, let A and B' be the signed sums on the larger and smaller sides and m≤4 be its number of marks. By orthogonal projection its dot to P from the host is (7A+sB')/v and the remaining squared norm is 4−m+(A−B')²/v. Cauchy–Schwarz therefore requires
`[1−(7A+sB')/v]²≤D[4−m+(A−B')²/v]`.
If a larger-side site of degree at least three were negatively marked, it would force at least three positive smaller-side marks and so the only possible type would be (A,B',m)=(−1,3,4). The inequality fails for this type throughout the stated range. All marks at those sites are thus nonnegative, and a unit contrast of two of them, as in the [host trace](../2026-12-07-order-324-41-43-host-side-eight/PROOF.md), gives weighted larger-side degree k≥9.

On the other hand, a low with A≥4 would have (A,B',m)=(4,0,4), and that type also violates the low-dot inequality throughout the range. Hence the signed total of larger-side marks is at most 3·152=456. But it equals sk−N≥9·70−172=458 even with all highs in the base. This contradiction proves the bound.
