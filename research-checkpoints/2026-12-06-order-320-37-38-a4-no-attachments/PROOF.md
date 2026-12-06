# Order 320, degree 37/38 and roots 4,32,40: no attached component

Consider the row with 72 highs and least-root multiplicity six. Write \(Q=40I-L\), \(P=(L-32I)(L-40I)-4J_{\rm all}\). High/low squared norms are 2/3 in \(Q\) and 22/18 in \(P\). A mixed-edge codegree is at most 26 and its projector pairing is at most 19; each mixed neighbor therefore spends at least three of a high's projector-deficit budget 88. The triangle identity \(2T=1052-k\) implies even mixed degree \(k\le28\), hence induced high degree at least ten. The high nonedge codegree cap is 26.

## Reduction to pure paired hosts

An opposite pair at its host \(J\) has mixed degree \(40-J\) and \(J-2\) common highs. Thus \(J\ge12\) is even and the pair has at most \(28-J\) common lows, giving at least 24 half-lows meeting just one of the two highs. For a host with \(p\) paired axes put \(j=J+1-p\). The projected center is the unit host axis, and the half-lows use \(\alpha_0=j/4+1/28\) of their norm in the local axes and the residual-center direction. Thus \(7\le j\le11\) and all their half entries have magnitude \(1/2\). The same [character-sum code bound](../2026-12-06-order-320-45-46-a4-ordinary-reductions/PROOF.md) for \(j=10,11\) yields at most sixteen words, using respective distance sets \(\{3,4,5,6\}\) and \(\{4,6\}\). Therefore \(j\le9\), \(p\ge4\) and \(J\) is 12, 14 or 16.

The full support and center-axis argument of the [pure paired reduction](../2026-12-06-order-320-45-46-a4-pure-paired-hosts/PROOF.md) applies with \(40\) in place of \(48\): each half-low propagates half-integrality to all occupied axes, so there are at most twelve axes in the connected attached component. An ordinary center-one host and a center-zero endpoint, neither supporting pairs, would have degree sum \(40-k\ge12\), requiring at least twelve nonpendant axes plus at least four paired pendants. Thus only attached axes are center-one, and there are at most two hosts. Any nonmixed center-zero axis at an ordinary root has even degree since the attached host is even and \(k\) is even. It must connect both hosts. If there were two hosts, the occupied-axis count would be \((J_1+J_2)/2+2\ge14\), impossible. Thus a component with attachments must be a single pure paired host.

If its weight is twelve, each high has mixed degree 28 and only four projector-deficit units remain after mixed neighbors. Each high's equality class has at least seven highs and hence contains an opposite pair among the six pairs. Their common-neighbor count is \(22+4=26\); they have ten common highs, so exactly sixteen common integral lows. Therefore this weight forces exactly \(2(28-16)=24\) half-lows.

## Projector moment bound

Put \(M\) for the half-low count, \(I=40-J-M/2\) for the integral-low count and \(\alpha=M/4-6\). Write \(R\) for the projection onto the 36-eigenspace of the \(Q\)-frame and \(C_0\) for its center projection; the frame operator is \(8I+28R+32C_0\). The \(P\)-vectors are \(\sqrt{28}R q_v\), with tight-frame bound \(1008=28\cdot36\). Put \(z=\sqrt{28}R e_0\) and \(u_i=\sqrt{28}R e_i\). The pendant energies give \(\|u_i\|^2=\alpha\), so the paired high \(P\)-vectors \(z\pm u_i\) have \(z\)-pairing \(q=22-\alpha=\|z\|^2\). The \(\sqrt{28}R\) image of the frame equation along pendant \(i\) sums to \(36u_i\). The two high roots contribute \(2u_i\), leaving \(\sum_{\rm half}s_i(v)p_v=68u_i\) with \(s_i(v)\) the pendant sign.

The same mixed-edge summation as in the [projector moment proof](../2026-12-06-order-320-45-46-a4-paired-moment-screen/PROOF.md) gives twice the \(z\)-pairing sum on the integral lows plus the sum on the half-lows as
\[
W=2(34\cdot22-(J-2)q)-68\alpha .
\]
Indeed the high-side mixed pairing sum is \(34\cdot22-(J-2)q\) per high, and on the low side the signs account for \(68p\alpha\) after summing over the \(p\) pendant axes. Write \(x\) for the integral-low sum; \(x\le19I\). With \(K=320-J-I-M\), Cauchy separately on the integral lows, half-lows, and exterior vertices gives projector energy at least
\[
Jq^2+x^2/I+(W-2x)^2/M+(Jq+W-x)^2/K.
\]
For each even \(24\le M\le36\) and \(J=12,14,16\), this convex quadratic has negative derivative at \(x=19I\) and already exceeds \(1008q\) there, by the exact replay. Thus weight 12 is excluded, and surviving weights 14/16 need \(M\ge38\).

## Sharpened bounds on balanced sign words

Let \(S\) be the half-low sign words on the \(p=7\) or \(8\) pendant axes, \(U=S\cup\bar S\), \(f=1_S-1_{\bar S}\). The [Walsh argument](../2026-12-06-order-320-45-46-a4-no-paired-hosts/PROOF.md) applies: columns are balanced, distinct words have distances in \(1,\ldots,6\) for \(p=7\) and \(2,\ldots,6\) for \(p=8\), distance-six pairs have identical residuals, and all words in a distance-six connected component have pairwise distances four or six. The slight change from \(3/68\) to \(1/28\) in the projected norm does not affect the distance tests or the forced residual equality. In particular \(S,\bar S\) are disjoint. The only Walsh levels of \(f\) are odd levels at least three.

For \(p=7\), each word has at most one distance-six neighbor, as two such neighbors of one word differ in just two coordinates. Put \(e\) for the number of distance-one edges from \(S\) to \(\bar S\); this is even and counts the words with a distance-six neighbor. The earlier energy argument gives \(12M\le4e+7(128-2M)\), first \(M\le40\) since \(e\le M\). For the only remaining \(M=38,40\), it also gives \(e\ge24\), hence \(M-e\le14\).

No word incident to a distance-six pair can have a distance-one neighbor in \(S\). Such a neighbor, if it flips the unique coordinate the pair shares, would be at distance seven from the other member. If it flips another coordinate it is at distance five from that other member. Full dots at distances one and five are respectively one and zero by the norm test. The two required residual dots then differ by one, impossible for the two members with equal residual. So the distance-one edges internal to \(S\) lie entirely among its at most fourteen unmatched words. A subset of \(u\le16\) cube vertices induces at most \(2u\) edges. For completeness the bound \(u\log_2(u)/2\) follows by splitting along a coordinate into sizes \(a\le b\), counting at most \(a\) cross edges, and using binary entropy \(H(a/(a+b))\ge2a/(a+b)\) by concavity on \([0,1/2]\). Thus \(E(S,S)\le2(M-e)\). Meanwhile the degree sum of \(U\) gives
\[
28M-896\le 4E(S,S)+2e\le 2M+6(M-e)\le164 .
\]
The left side is at least 168, contradiction.

For \(p=8\), the distance-six graph of \(S\) has maximum degree four by the disjoint-two-coordinate argument in the earlier proof. A vertex of degree four is the center of an isolated star in that graph. Translate its word to zero. Its four neighbors are the complements of four disjoint coordinate pairs partitioning the eight axes. A further word in their residual class must have weight four or six and distance four or six from every neighbor. A new weight-six word would have to omit a pair disjoint from all four pairs, impossible. A weight-four word must meet each pair (otherwise it is at distance two from that neighbor), hence meets each exactly once and is at distance four from all five listed words. Thus no distance-six edge leaves the five-vertex star. The distance-six graph consequently has average degree at most three: all components with a degree-four vertex are such stars, and the rest have maximum degree three.

Now \(U\) is distance-one independent. The [previous Walsh and cube-boundary calculation](../2026-12-06-order-320-45-46-a4-no-paired-hosts/PROOF.md) still gives lower distance-two Laplacian energy \(52M\) and boundary upper bound \(64M-128M^2/(256-2M)\). But distance-two edges from \(S\) to \(\bar S\) now number at most \(3M\) by the average-degree bound on distance-six edges in \(S\). Hence
\[
52M\le12M+64M-128M^2/(256-2M),\qquad
M\le384/11<38 ,
\]
contradiction. Both weights are excluded. No ordinary attachment can occur in this row. Exceptional and attachment-free components still require separate treatment.
