# Every attachment-free base is bipartite in the 45/46 least-root-four row

The [previous reductions](../2026-12-06-order-320-45-46-a4-no-nonbipartite-12/PROOF.md) leave at most eleven axes in an attachment-free nonbipartite base, and the [small-base argument](../2026-12-06-order-320-45-46-a4-ordinary-reductions/PROOF.md) already excludes seven or fewer. Consider such a base on \(8\le t\le11\) axes with \(m\) highs (edges). Its span \(U\) consists of the whole coordinate space, and the projected center is the half-ones vector by the odd-cycle argument. The sum of all projected coordinates is \(24t\), and the \(m\) highs in this component contribute \(2m\) to this sum and to the frame trace on \(U\). Outside highs are orthogonal to \(U\).

## Allowed low projections

For a low the connected root equations force the coordinates either all integral or all half-integral not integral. Integer coordinates have magnitude at most one by the norm budget three. If some coordinate is \(-1\), every neighbor in the base must have coordinate \(+1\) by the edge sum being zero or one. Base degree is at least \(13-t\ge2\), since any endpoint pair sums to at least twelve. So this is impossible unless the negative vertex has degree two and the remaining coordinates are precisely two positives. That would have norm square three and sum one; there would be no residual norm outside \(U\), and its center pairing \(1/2\) would not equal one. Thus the integral projections are binary. At most two ones are possible, since three would saturate the norm and give center pairing \(3/2\ne1\).

The half-integral coordinates all have magnitude \(1/2\): any magnitude \(3/2\) raises norm by two beyond \(t/4\ge2\). A half low with \(r\) negative coordinates has projected sum \(s=t/2-r\) and square \(t/4\). At most one half low has \(r=0\). For \(t\ge9\), its fixed projection has square \(t/4>2\), so two copies would have mutual dot at least \(2(t/4)-3>1\). For \(t=8\), the projection square is two, and the projected center pairing is two, requiring residual center pairing \(-1\). The residual center has square \(20/3-2=14/3\), so the two lows would share a fixed extra projection of square \(3/14\), again making their full mutual dot exceed one.

## Counting the projector energy outside the base

Let \(N_2\) count the binary lows with two ones, and sum over half lows using their projected coordinate sums \(s\). The lows contribute \(24t-2m\) to the coordinate sum. Hence exactly
\[
Z=260-24t+2m+N_2+\sum_{\rm half}(s-1)
\]
lows have zero projection onto \(U\), by subtracting the number of nonzero binary and half projections from 260. Together with \(60-m\) outside highs they are vertices orthogonal to \(U\). Their projector norm squares total \(24Z+28(60-m)\).

The trace of the \(Q\)-frame on \(U\) is \( (19/2)t+36\operatorname{tr}_U R\), where \(R\) is its 44-eigenprojector of rank five, by the [earlier trace computation](../2026-12-06-order-320-45-46-a4-ordinary-reductions/PROOF.md). Comparing projected sums to actual projected squares now gives equality:
\[
(19/2)t+36\operatorname{tr}_U R
=24t+\sum_{\rm half}(t/4-s).
\]
Consequently \(36\operatorname{tr}_{U^\perp}R=180-(29/2)t+\sum_{\rm half}(s-t/4)\). The full \(Q\)-frame operator is at most \(48I\); the frame of the vertices orthogonal to \(U\), a subfamily, is therefore at most \(48\) times the orthogonal projector onto \(U^\perp\). Since \(P_{vv}=36\langle q_v,Rq_v\rangle\), these vertices' total \(P\)-energy is at most \(36\cdot48\operatorname{tr}_{U^\perp}R\). Subtract this upper bound from the required \(24Z+28(60-m)\). Using \(s=t/2-r\) per half low, the difference is
\[
-720+20m+120t+24N_2+\sum_{\rm half}24(r-1).
\]
Each term in the final sum is nonnegative except an all-positive half low, which is unique if it exists. For \(t\ge8,m\ge1\) the difference is at least \(-720+20+960-24=236>0\). Contradiction.

Thus all attachment-free ordinary bases in this row are bipartite. E7 and the remaining paired hosts are separate cases and the overall spectrum remains open.
