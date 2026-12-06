# Paired weight 12 is impossible, and weights 14/16 need at least 36 half-lows

For the order-320 degree-45/46 spectrum with roots 4, 40, 48, use the [pure paired reduction](../2026-12-06-order-320-45-46-a4-pure-paired-hosts/PROOF.md). A paired host has weight \(J=2p\in\{12,14,16\}\), high graph \(K_J\) minus a perfect matching and mixed degree \(k=48-J\). Write \(I\) for the number of adjacent integral lows (hitting all \(J\) highs) and \(M\) for the number of half-integral lows (hitting one per pair). Thus \(M=2(k-I)\ge24\) is even.

Let \(q_v\) be the vertex vectors in the \(Q=48I-L\) Gram space and \(F\) its frame operator. With \(R\) the projection onto the 44-eigenspace and \(C_0\) the center projection, \(F=8I+36R+40C_0\). The vertex vectors of the projector Gram \(P=(L-40I)(L-48I)-6J_{\rm all}\) are \(p_v=6R q_v\), since \(P=1584E_4\) on the vertex space. Write \(z=6R e_0\) for the host axis image and \(u_i=6R e_i\) for its \(p\) pendant axis images.

## A moment identity across all mixed edges

Every pendant is orthogonal to the center. Its frame energy is \(2+M/4\) from the two opposite highs and the half-lows, so
\[
\|u_i\|^2=\alpha=M/4-6.
\]
For either root of a high pair the \(P\)-vector is \(z\pm u_i\), of square 28. Hence \(z\cdot u_i=0\), \(\|z\|^2=28-\alpha\), and \(z\) pairs to every host high by \(28-\alpha\). The sum of all high \(P\)-vectors on this host is \(Jz\). The projector pairing of one high with its opposite mate is \(28-2\alpha\); subtracting that mate and itself from the sum gives \((J-2)(28-\alpha)\) as its sum over adjacent highs. Therefore its sum of projector pairings to mixed neighbors is \(42\cdot28-(J-2)(28-\alpha)\).

For a half-low \(v\), let \(s_i(v)=\pm1\) record its chosen root at pendant \(i\), equal to twice its coordinate there. The frame equation gives
\[
\sum_v\langle q_v,e_i\rangle p_v=44u_i.
\]
The two highs on pendant \(i\) contribute \(2u_i\), and only half-lows contribute besides them. Consequently \(\sum_{\rm half}s_i(v)p_v=84u_i\). Summing all projector pairings on mixed edges gives a contribution \(J\sum_{\rm integral}z\cdot p_v\) from integral lows and \(p\sum_{\rm half}z\cdot p_v+84p\alpha\) from half-lows. Divide by \(p=J/2\) and compare with the high-side sum to get
\[
2\sum_{\rm integral}z\cdot p_v+\sum_{\rm half}z\cdot p_v
=50k-2(3J-32)+(2J-88)\alpha.
\]
Thus if \(\delta_v=25-z\cdot p_v\), the weighted deficit \(2\sum_{\rm integral}\delta_v+\sum_{\rm half}\delta_v\) equals \(2(3J-32)+(88-2J)\alpha\). Integral lows are adjacent to all paired highs, each of whose pairings is at most 25, so their deficits against the average \(z\) are nonnegative. The unweighted deficit \(D=\sum_{\rm integral,half}\delta_v\) is therefore at most
\[
D_{\max}=2(3J-32)+(88-2J)\alpha.
\]
No sign assumption on individual half-low deficits is needed.

## Full projector frame contradiction

The \(n_0=J+I+M=48+M/2\) vertices consisting of the host highs and adjacent lows have scalar pairings against \(z\) of sum at least
\[
B=J(28-\alpha)+25(n_0-J)-D_{\max}
\]
and squared sum at least
\[
D_2=J(28-\alpha)^2+625(n_0-J)-50D_{\max},
\]
using \((25-\delta)^2\ge625-50\delta\). The full projector frame has scalar sum zero and squared sum \(1584\|z\|^2\). For \(B>0\), the remaining \(320-n_0\) scalar pairings have square sum at least \(B^2/(320-n_0)\). For each \(J\in\{12,14,16\}\) and each even \(M\in\{24,26,28,30,32,34\}\), the exact table has \(B>0\) and
\[
D_2+B^2/(320-n_0)>1584(28-\alpha),
\]
a contradiction. In particular the [previous weight-12 saturation](../2026-12-06-order-320-45-46-a4-pure-paired-hosts/PROOF.md) forces \(M=24\), so excludes that weight outright.

Thus every attached component would have weight 14 or 16 and at least 36 half-integral lows. This does not yet exclude the full row.
