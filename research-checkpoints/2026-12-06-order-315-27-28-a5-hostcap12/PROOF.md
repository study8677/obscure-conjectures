# Excluding host weights 13 and 14 in the 27/28 row

The [unattached roster](../2026-12-06-order-315-27-28-a5-noattachments/PROOF.md) has no host above weight 14. At weight 14 all incident highs are marked and have other port weight two, mixed degree 14 and no common external label. At weight 13 they have other port weight one or three, respectively mixed degree 16 or 14, again without a common external label.

The \(P\)-neighbor sum at a high is \(23\cdot12=276\). The clique of \(J\) highs contributes \((J-1)(J-2-7)\) plus low coactivations. Each mixed pairing is at most nine. A high neighbor on the other port of weight \(A\) has at most \(A-2\) common highs and \(k\) common lows, hence pairing at most \(A-2+k-7\). A light mask hits at most four clique highs; at a fixed high each mixed neighbor can be charged three baseline coactivations, so a heavier low hitting \(r\) highs contributes excess \(r-4\). In all three roster modes the required heavy excess is at least 36 at every high.

In the \(Q=30I-L\) host projection, the high Gram is \(I+\mathbf1\mathbf1^{\mathsf T}\). The squared residual norm of a low mask of size \(r\) in units \(J+1\) is \(3(J+1)-(J+1)r+r^2\). Two masks of sizes \(r,t\), overlap \(o\) and adjacency \(e\) have residual dot \((J+1)(e-o)+rt\). A nonfull mask cannot hit more than eleven highs: any missed high would already share all \(r\) high neighbors with the low, against mixed nonedge cap 11. The low pair codegree caps are 12 on an edge and nine on a nonedge. Applying these and squared Cauchy gives the exact pairing tables in the replay.

## Weight fourteen

The heavy sizes are 11 and 14. There is at most one full mask, as two would share fourteen highs. A size-11 low saturates the mixed nonedge cap with any missed high, so no low neighbor of it can hit a missed high. A full mask must be adjacent to a size-11 mask by the pairing table, contradicting this condition. Likewise two size-11 lows can only be adjacent if their omitted triples intersect exactly once; one would then hit a missed high of the other. Hence their omitted triples are pairwise disjoint and there are at most four. Neither a single full nor four size-11 masks can contribute the required 36.

## Weight thirteen

The heavy sizes 10, 11 and 13 are called minima, middles and fulls. There is at most one full. A middle saturates the mixed nonedge cap at each missed high. An adjacent low would therefore have to hit only highs in that middle's mask. A full cannot be contained there, yet the pairing table requires adjacency between a full and a middle. For a minimum or another middle, adjacency would require an overlap of respectively ten or eleven by containment, also disallowed by the pairing table. Thus the middle masks are mutually nonadjacent with disjoint omissions, and no full can coexist with a middle. A middle and a minimum are nonadjacent with overlap eight, so their omitted sets are disjoint.

If a full and minimum coexist, they are adjacent. The minimum already shares ten highs with each omitted high, permitting at most one common low there; the full uses that slot. Another adjacent minimum would have omitted triple intersecting the first one exactly once and would hit two of its omissions, impossible. Thus minima are independent and their triples disjoint when a full exists. A full and at most four minima give excess at most \(9+4\cdot6=33\).

If only middles occur, disjoint omitted pairs bound their population by six; a high missed by one of them gets at most \(5\cdot7=35\) excess. Otherwise, when no full occurs and a minimum exists, all minimum residual vectors coincide. Each middle pairs by \(-2\) to that common residual of squared norm two. Subtract this direction: middle residuals have squared norm seven, and distinct middles (always nonadjacent) pair by \(-7\). Hence they are antipodal and there are at most two.

For a minimum with omitted triple \(T\), the mixed nonedge cap at every high in \(T\) leaves at most one common-low slot. Each adjacent minimum hits two elements of \(T\), so a minimum has at most one adjacent minimum. The omitted triples of \(b\) minima therefore have union size at least \(3b-\lfloor b/2\rfloor\), disjoint from the \(2m\) omitted axes of the \(m\) middles. For \(m=0,1,2\), this bounds \(b\) by \(5,4,3\), respectively. When \(m=0\), a high omitted by a minimum receives at most \(6(b-1)<36\). When \(m>0\), a high omitted by a middle receives at most \(6b+7(m-1)<36\).

Both weights are excluded. The marked roster has 45 modes and the spectral row remains open.
