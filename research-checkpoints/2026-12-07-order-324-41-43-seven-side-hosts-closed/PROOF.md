# Excluding the seven-side ordinary bipartite host family

The model is the order-324 degree-41/43 spectral row, with 152 lows and 172 highs. For a bipartite host with smaller side seven and larger side \(s\), the [tail bound](../2026-12-07-order-324-41-43-side-seven-tail-cap/PROOF.md) and [weighted-degree screen](../2026-12-07-order-324-41-43-sevenside-weight-nine/PROOF.md) reduce the family to \(19\le s\le69\) and 2,134 exact outside-budget and weight-nine survivors. The [previous block analysis](../2026-12-07-order-324-41-43-sevenside-block-cap/PROOF.md) gives maximum host degree 35. The [first refinement](../2026-12-07-order-324-41-43-seven-side-safe-block-cap-14/PROOF.md) concentrated on 15 or 18 chosen safe blocks; here the missing-neighbor count treats larger cross-block multiplicities too.

Choose \(q\ge5\) safe sites on the larger side. A vertex has the same number \(r\) of neighbors in each chosen block other than its own, or in all of them if it is outside. A high within a block has \(7+r\) neighbors in its own block and \(r\le1\), and a low within has \(5+r\). Suppose a smaller-side site \(y\) has at least two chosen safe neighbors. Choose a high \(x\) corresponding to an edge from one of these sites \(i\) to \(y\). A high from the other such edge is adjacent to \(x\) in a different chosen block. Thus \(r_x=1\), and its neighborhood consists of eight own-block neighbors, \(q-1\) cross-block neighbors, and \(M=36-q\) external neighbors (outside all chosen blocks).

Count missing edges in the neighborhood of \(x\). For any cross-block neighbor with parameter \(r\), its links to the eight own-block neighbors of \(x\) number at most \(r-1\) since it already links to \(x\). If \(r\ge2\) this neighbor is a low. Its degree bound permits at most \(36-qr\) neighbors outside all blocks. It therefore misses at least \(M-(36-qr)=q(r-1)\) of \(x\)'s external neighbors. This more than makes up the \(r-1\) allowance. Thus the missing edges in the own-to-cross and cross-to-external pairs together are at least \(8(q-1)\).

Each external neighbor of \(x\) with \(r\le2\) misses at least seven own-block neighbors. For one with \(r\ge3\), the loss from that baseline is at most \(r-2\). That external vertex has at most \(43-qr\) neighbors outside the union of blocks, and hence misses at least \(M-1-(43-qr)=q(r-1)-8\) other external neighbors of \(x\). Sum these missing incidences and divide by two to account for possible double counting. Since \(q\ge5\) and \(r\ge3\), \((q(r-1)-8)/2\ge r-2\). This compensates all losses and establishes a missing count at least \(7M\) in the own-to-external and external-to-external pairs. The two counted collections are disjoint.

Thus \(T(x)\le\binom{43}{2}-8(q-1)-7(36-q)=659-q\). From the earlier cubic spectral identity, \(T(x)=640+h_x\) with \(h_x\) the number of high neighbors. Within the ordinary line host alone, \(h_x\ge\deg(i)+\deg(y)-2\). Consequently whenever \(y\) sees at least two chosen safe vertices,
\[
q+\deg(i)+\deg(y)\le21
\]
for each chosen safe neighbor \(i\). In particular choosing a small-side site with at least \(\lceil qa/7\rceil\) such neighbors, if all chosen safe degrees are at least \(a\) and this ceiling is at least two, gives \(q+a+\lceil qa/7\rceil\le21\). We only use this latter test for \(a\ge3\) and \(q\ge5\), when the ceiling condition holds.

## Exact incidence compression

In an earlier surviving profile let \(f\) be the guaranteed-safe threshold (three or four). Choose all \(q\) X sites whose degrees are at least \(f\); there is at least one by the earlier edge count. The other X sites need not be unsafe, but they have degree less than \(f\). The base degrees share a parity \(\pi\); thus the total edge count \(N\) satisfies \(N\equiv\pi\equiv s\pi\pmod2\). Let \(a\) be the least integer of this parity at least \(f\), and \(b\) the greatest integer of the parity less than \(f\). The chosen sites have at least \(qa\) incidences and the others at most \(b(s-q)\).

Let \(h\) count the Y sites with at least two chosen safe neighbors. Such a site has degree at most \(P\), the parity-rounded minimum of \(s,35,21-q-a\) (omit \(21-q-a\) when \(q<5\)). The other \(7-h\) sites have at most one chosen neighbor and at most \(s-q\) other neighbors, so their degrees are at most \(Q\), the parity-rounded minimum of \(s,35,s-q+1\). The chosen-site incidences are at most \(G=h\min(P,q)+(7-h)\). Necessary conditions are therefore
\[
qa\le G,\qquad
N\le\min\bigl(hP+(7-h)Q,\ b(s-q)+G\bigr).
\]
The script regenerates the 2,134 earlier \(k=9\) profiles with the existing exact outside and degree screen, including validation of the earlier eight \(k=10\) dual certificates. It exhausts both parities, all positive \(q\le s\), and all \(h=0,\ldots,7\); no profile satisfies these two inequalities and the safe-site ceiling. This concludes only the smaller-side-seven host family.
