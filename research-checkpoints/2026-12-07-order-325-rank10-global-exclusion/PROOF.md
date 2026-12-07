# No ordinary nonbipartite rank-10 components in either order-325 row

Use the [residual-axis analysis](../2026-12-07-order-325-rank10-cap38/PROOF.md). The high component is represented by base edges \(e_i+e_j\) on ten ordinary sites. The projection of \(P\) on these sites has all entries \(1/2\), and the total vertex sum is \(M P\), where \(M=35\) or \(39\). Thus the sum of all ten ordinary coordinates over all vertex vectors is \(5M\). Every other high component is orthogonal to these ten coordinates.

Lows have squared norm three. The ordinary projections are integral or strictly half-integral, and at least one is half-integral. A half-integral projection has ten entries \(\pm1/2\); its residual has squared norm \(1/2\). The residual lines are mutually orthogonal when distinct, and the scaled charge \(p=\sqrt2\langle P,u\rangle\), after orienting the unit axis \(u\), is zero or one. There is at most one axis of each charge, as proved in the axis analysis. A half on a charged axis has four negative sites if its axis sign is positive, or two if negative; one on an uncharged axis has three ordinary negatives for either sign. Let \(a,b,h\) count these three cases respectively (zero if the corresponding axis is absent). For every half low the ordinary negative sites form an independent set in the base.

## Integral contributions to the coordinate sum

An integral projection uses zero, one or two ordinary marks. Three would use all squared norm and pair to an odd half-integer with \(P\), not one. In a one-mark projection the mark is positive, since a negative mark would give dot \(-1\) with any high incident to that ordinary site. Fix any half-residual axis. Every one-mark low has scaled coordinate \(+1\) or \(-1\) on this axis by the axis analysis. For a fixed ordinary site and axis sign, the common projection onto the ordinary span plus the axis has squared norm \(3/2\), and the residuals have squared norm \(3/2\) and pairwise inner products at most \(-1/2\). Thus a group of \(n\) such lows has residual sum of squared norm at most \(n(4-n)/2\), in particular \(n\le4\). At size four the residual sum vanishes. Any one-mark low at a different site with opposite axis sign would pair to \(-1/2\) with the average of those four (their ordinary marks are disjoint and the axis dot is \(-1/2\)), contradicting nonnegative adjacency bits. If no sign group is full there are at most \(10\cdot2\cdot3=60\) one-mark lows. If one is full there are at most \(8+9\cdot4=44\). In either case their total ordinary contribution is at most 60.

A two-positive-mark low requires a missing base edge as support. Its ordinary projection has squared norm two and is unique among lows. To see this, duplicate projections would give opposite unit residuals. The projected dot with every other vertex is integral: this is evident for integral projections and it holds for half-integral projections because the two half coordinate values sum to an integer. Thus the two full adjacency bits, whose average is that integer, are equal, forcing every other vertex to be orthogonal to the residual direction. The full Gram frame would have eigenvalue two on that direction; its minimum eigenvalue on the vertex span is nine. The two-mark low also has zero coordinate on every half-residual axis by the axis analysis. It therefore cannot use a support consisting of two negative sites of any half low, since the full dot would be \(-1\). Let \(U\) be the number of distinct ordinary pairs that occur among the negative sites of at least one half low. These are all missing base edges. If the base has \(m\) edges, there are at most \(45-m-U\) two-positive-mark lows. All other integral projections except the one-mark lows have nonpositive ordinary coordinate sum.

The highs contribute \(2m\). Charged positive halves contribute one ordinary unit each, charged negative halves three, and uncharged halves two. Thus all vertices satisfy the necessary inequality
\[
5M\le 2m+60+2(45-m-U)+a+3b+2h
=150+a+3b+2h-2U.
\]

## Count forbidden pairs

- Two charged positive halves have ordinary negative sets of size four, with intersection size one or two: their full dot is intersection size minus one. If several contain a fixed pair, their other two sites must be pairwise disjoint, so at most four may contain that pair. Counting their six pairs each gives \(3a\le2U\).
- Two charged negative halves have ordinary negative sets of size two and full dot one plus the intersection size. Their sets are therefore pairwise disjoint, so \(b\le5\), and they give \(b\) distinct forbidden pairs.
- Two uncharged halves of the same axis sign have ordinary negative sets of size three; the full dot is the intersection size. Their negative sets share at most one site. Thus each forbidden pair can be contained in at most one uncharged half of each sign, and the uncharged halves give at least \(3h/2\) forbidden pairs.
- A charged negative half and an uncharged half have orthogonal residuals; their ordinary dot is the intersection size of their negative sets (of sizes two and three). Hence their intersection has size at most one. The \(b\) forbidden pairs from charged negative halves are disjoint from the uncharged forbidden pairs. This gives \(3h+2b\le2U\).

Adding \(3a\le2U\) to twice \(3h+2b\le2U\) gives
\[
3a+6h+4b\le6U.
\]
Since \(b\le5\), it follows that \(3(a+3b+2h)\le6U+25\), hence \(a+3b+2h\le2U+8\) by integrality. Thus \(5M\le158\), whereas \(M\ge35\) gives \(5M\ge175\). No ordinary nonbipartite rank-10 component can occur in either row.
