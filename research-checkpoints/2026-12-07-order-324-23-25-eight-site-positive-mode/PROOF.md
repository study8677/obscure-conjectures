# A degree-eight site can force one extra mode

Consider an ordinary bipartite host whose smaller side has at most eight sites. As in the [degree-nine check](../2026-12-07-order-324-23-25-nine-site-mode-rank/PROOF.md), eliminate the strictly negative larger-side block from the signless Laplacian minus nine times identity. The small-side Schur complement is (S=operatorname{diag}(d_i-9)+BWB^mathsf T), with each larger-side site y of degree (e_y) carrying weight (w_y=1/(9-e_y)>0).

Suppose all j small-side sites of degree at least ten have degree 17, and there is a small-side site x of degree eight. Restrict the form to those j degree-17 sites, denoted H, and x. Let (W_x=sum_{yin N(x)} w_y), and let (c_i) be the sum of (w_y) over neighbors y of x also adjacent to (iin H). Connectivity and at least two smaller-side sites imply one neighbor of x has degree at least two, so (W_x>1). Since x has eight neighbors,
$$
8(W_x-1)=sum_{yin N(x)}(e_y-1)w_y ge sum_{iin H} c_i,
qquad 0le c_ile W_x.
$$
Consequently (|c|^2le 8W_x(W_x-1)).

Put coordinate one on x, and denote the coordinates on H by u. Keeping the terms from the neighbors of x and applying weighted Jensen, the quadratic form is bounded below by
$$
-1+8|u|^2+W_x\big(1+c^mathsf T u/W_x\big)^2.
$$
The minimum over u of the last two terms is (W_x/(1+|c|^2/(8W_x))), as can be seen by splitting into the direction of c and its orthogonal complement. This is at least one. If the inequality for (|c|^2) is strict, the form is positive. In the equality case, (c
e0) and every nonzero (c_i) equals (W_x). The unique minimizing u has a negative coordinate at those i and zero coordinates elsewhere. At least one such site i has further neighbors not adjacent to x because its degree is 17 rather than eight. One of the omitted squared terms then evaluates to a positive value at that minimizing u: all nonzero coordinates in its mask are negative, and at least i occurs. Thus the full form remains strictly positive. On vectors whose x coordinate is zero it is positive by the (8I) term, and any other vector scales to the case considered. Therefore p≥j+1.

The checker repeats the [degree-partition capacity screen](../2026-12-07-order-324-23-25-neighbor-capacity/PROOF.md) on its surviving profiles. It rejects a partition with required mode count p=j when the smaller side has at most eight sites, all its degrees at least ten equal 17, and degree eight occurs. All other tests are unchanged. It uses the upstream digest-verified census and checks the digest of the newly surviving profiles. The spectral row is not closed.
