# Order 320, degree 37/38 least root four: no E6, E8, or nonbipartite base

Use \(Q=40I-L\) and \(P=(L-32I)(L-40I)-4J_{\rm all}\) from the [attachment exclusion](../2026-12-06-order-320-37-38-a4-no-attachments/PROOF.md). The row has 72 highs, the high/low \(P\) diagonals are 22/18, the least-root rank is six, and the mixed degree \(k\) is even and at most 28. The full \(Q\) frame has operator \(8I+28R+32C_0\), with \(R\) the rank-six 36-eigenspace projector and \(C_0\) the center projector. In particular \(P_{vv}=28\langle q_v,Rq_v\rangle\).

A genuine E8 component has no more than 36 highs by tensor squares. An outside high forces the norm square \(s\) of the projected center to satisfy \(0<s<8\). E8 self-duality makes its pairings to all vertices integers, with sum \(40s\) and squared sum at most \(36s+4s^2/8<40s\) by the frame spectrum, impossible.

## E6

The [exact E6 geometry](../2026-12-06-order-320-45-46-a4-no-e6-e8/PROOF.md) transfers unchanged: induced high degree at least ten forces exactly ten (the maximum in E6), hence the component center has square \(m/12\), has 16 roots in its slice, and every nonadjacent pair has six common highs within that component. Each high has 28 mixed neighbors at deficit at least three, leaving at most \(88-84=4\) for high neighbors. Thus its \(P\)-vector equality class contains at least seven highs. On such a class \(8E_{32}=Q-P/28-J_{\rm all}/8\) restricts to \(Q-(51/56)J_{\rm all}\). Since \((51/56)(7/6)>1\), a nonadjacent pair in a class must be adjacent to every other member, by excluding an edge and isolated vertex or an independent triple in that restriction. Thus a nonclique class has at most eight members; a clique class has at most six by rank. The 16 highs must split into two classes of size eight. Each high has at least three adjacent vertices in the other class, making their integer projector pairing at least 21 by the remaining budget four. All entries of \(P\) on the component are therefore at least 21. But on the ones vector supported there the quadratic form of \(8E_{32}\) is at most \(16\cdot12-16^2(21/28+1/8)<0\), impossible.

## Nonbipartite simple bases

In such a base on \(t\) axes the support span \(U\) is all the coordinates (the connected odd cycle forces it). The projected center \(c_U\) is the half-ones vector, with square \(t/4\). The sum of all projected coordinates is \(20t\); the \(m\) highs in the component contribute \(2m\), while all other highs project to zero. For an active low (one with nonzero projection) write \(s_v\) for its projected coordinate sum and \(q_v^\ast\) for its projected squared norm. The number of lows projecting to zero is \(248-(20t-2m)+\sum_{\rm active}(s_v-1)\).

The frame trace on \(U\) equals \(9t+28\operatorname{tr}_U R\). It also equals \(20t+\sum_{\rm active}(q_v^\ast-s_v)\), since the highs have equal squared norm and coordinate sum. The frame of vertices projecting to zero lies in \(U^\perp\) and has operator at most 40 there. Hence the sum of their projector diagonals is at most \(28\cdot40\operatorname{tr}_{U^\perp}R\). Subtracting this upper budget from the required sum of diagonals of the zero-projection highs and lows gives
\[
-672+14m+80t+\sum_{\rm active}(40q_v^\ast-22s_v-18).
\]
This difference must be nonpositive.

A low's coordinates are all integral or all half-integral nonintegers, by the edge equations on a connected base. In the integral case, all entries are zero or of magnitude one because the norm budget is three. For a nonzero projection with \(u\) positives and \(v\) negatives the summand is \(18u+62v-18\ge0\). If \(t\ge13\), half-lows are impossible, and the displayed difference is strictly positive.

For \(8\le t\le12\), half entries all have magnitude \(1/2\), since increasing one magnitude to \(3/2\) would exceed norm three. A half-low with \(r\) negative signs contributes \(-t-18+22r\), nonnegative for \(r\ge2\). There is at most one low for each sign word with \(r=0\) or \(1\). For \(t\ge9\) the square of its local projection exceeds two, and duplicates would pair above one; at \(t=8\) the square is two but these two types have nonzero fixed residual-center pairing, adding a shared positive squared projection and giving the same conclusion. Hence the negative sum is no worse than \(-(t+18)-t(t-4)\). The endpoints of each edge have degree sum at least 12, so every base degree is at least \(13-t\), giving \(m\ge t(13-t)/2\). Substituting these lower bounds makes the difference positive for all \(8\le t\le12\).

Finally \(t\ge7\) from the same degree sum. At \(t=7\) the base would be \(K_7\), with high degree ten. The same projector equality-class argument gives a class of at least seven, but a clique class there has size at most six, and a nonclique class has size at most six because any disjoint pair of base edges has at most four common highs. Thus \(t=7\) is impossible too.

Every component of this row is consequently either E7 or an attachment-free bipartite simple line base. This is not a full exclusion of the spectrum.
