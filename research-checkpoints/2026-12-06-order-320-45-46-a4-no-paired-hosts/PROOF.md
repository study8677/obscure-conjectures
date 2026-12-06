# Order 320, 45/46 least root four: all paired hosts excluded

Consider the order-320 row with degrees 45/46 and positive roots 4, 40, 48. The [pure paired reduction](../2026-12-06-order-320-45-46-a4-pure-paired-hosts/PROOF.md) and [projector moment screen](../2026-12-06-order-320-45-46-a4-paired-moment-screen/PROOF.md) leave only isolated fully paired hosts of weight \(J=14,16\), with \(M\ge36\) half-lows and \(I=48-J-M/2\) integral lows. This closes those two weights.

## Sharper lower bounds on the half-low count

Retain the notation of the previous moment screen: put \(\alpha=M/4-6\), \(q=28-\alpha\), \(K=320-J-I-M\) and let \(z\) be the host-axis projector vector with square \(q\). Its scalar pairing with each host high is \(q\). Write \(x\) for its scalar pairing sum on the integral lows. Its sum on the half-lows is \(W-2x\), where the previous exact identity gives
\[
W=50(48-J)-2(3J-32)+(2J-88)\alpha .
\]
Each integral low is adjacent to all host highs, so \(x\le25I\). By Cauchy, separately on the integral lows, half-lows, and the other \(K\) vertices, total projector energy is at least
\[
E(x)=Jq^2+x^2/I+(W-2x)^2/M+(Jq+W-x)^2/K.
\]
In the finite ranges checked below \(I>0\), and this is a convex quadratic with negative derivative at \(x=25I\); hence its minimum over the permitted \(x\) is attained there. Exact rational arithmetic gives \(E(25I)>1584q\) for \(J=14\) and \(M=36,38,40,42,44\), and for \(J=16\) and \(M=36,38,40,42,44,46,48\). This contradicts the tight frame energy \(1584q\). It follows that \(M\ge46\) for weight fourteen and \(M\ge50\) for weight sixteen.

## Binary words and a forced equality

The half-low sign words on the \(p=J/2\) pendant axes form a set \(S\subseteq\{0,1\}^p\) of size \(M\). Each column is balanced since the sum of all \(Q\)-vectors is 48 times the full center, which vanishes on each pendant axis, and the two highs at that pendant cancel. Their projected local axes and residual-center direction use squared norm \(a=(p+1)/4+3/68>2\), and their pairwise projected product for words at Hamming distance \(d\) is \(a-d/2\). Distinct vertices have full product zero or one, and the remaining residual dot is bounded in magnitude by \(3-a\). This proves distinct words and the following distance sets by rational comparison: \(\{1,2,3,4,5,6\}\) when \(p=7\) and \(\{2,3,4,5,6\}\) when \(p=8\). In particular \(S\) does not meet its binary complement \(\overline S\).

For a distance-six pair, the projected dot is \(a-3\), so the full dot must be zero and the remaining residual dot must be \(3-a\), attaining Cauchy. That pair has identical residual vectors. In particular all vertices in one distance-six connected component have identical residuals. Any distinct words in that component must be at distance four or six because their full mutual dot is then \(3-d/2\). For \(p=7\), two different distance-six neighbors of a word would have mutual distance two, impossible; thus each word has at most one such neighbor. For \(p=8\), each distance-six neighbor flips the complement of two axes, and the excluded pairs of axes for distinct neighbors must be disjoint: otherwise their distance is two. Hence each word has at most four distance-six neighbors.

## Walsh energy bounds

On the \(p\)-cube put \(f=1_S-1_{\overline S}\) and \(U=S\cup\overline S\). Its squared norm is \(2M\). Complementation negates \(f\), so its Walsh expansion has only odd levels; column balance kills level one. A Walsh character on \(k\) axes has distance-one adjacency eigenvalue \(p-2k\) and distance-two adjacency eigenvalue \(((p-2k)^2-p)/2\), since \(A_1^2=pI+2A_2\). These identities follow by flipping coordinates and summing the signs of the character. The Laplacian quadratic form is the sum of \((f(x)-f(y))^2\) over unordered distance edges.

For \(p=7\) the distance-one Laplacian has eigenvalue at least six on the surviving levels. There are at most \(M\) distance-one edges from \(S\) to \(\overline S\) (they correspond to distance six in \(S\)). Edges from \(U\) to its complement number at most \(7(128-2M)\). Therefore
\[
12M\le4M+7(128-2M),\qquad M\le448/11<46.
\]

For \(p=8\), \(U\) is independent in the distance-one cube: distance one and seven are forbidden in \(S\). Thus \(\langle f,A_1 f\rangle=0\). If \(w_3,w_5,w_7\) are the normalized masses of the only surviving Walsh levels, then \(2w_3-2w_5-6w_7=0\) and their sum is one, so \(w_7\le1/4\). The distance-two adjacency eigenvalues on these levels are \(-2,-2,14\), hence the distance-two Laplacian energy is at least \(26\|f\|^2=52M\). Distance-two edges from \(S\) to \(\overline S\) correspond to distance six and number at most \(4M\). To bound the remaining distance-two boundary, put \(Q_0=|U|=2M\) and let \(d_x\) count the distance-one neighbors in \(U\) for \(x\notin U\). Since \(U\) is independent, \(\sum d_x=8Q_0\); by \(A_1^2=8I+2A_2\) the distance-two boundary size of \(U\) is \(32Q_0-\tfrac12\sum d_x^2\), at most \(32Q_0-32Q_0^2/(256-Q_0)\). Therefore
\[
52M\le16M+64M-\frac{128M^2}{256-2M},\qquad M\le896/23<50.
\]
Both cases contradict their projector-moment lower bounds. Thus there are no attached ordinary components in this spectrum. E7 and attachment-free bipartite components remain open, so the spectrum is not yet excluded.
