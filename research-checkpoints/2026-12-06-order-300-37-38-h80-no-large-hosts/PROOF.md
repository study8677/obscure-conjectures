# Removing large hosts in the 80-high degree-37/38 spectrum

The [candidate row and exceptional-component exclusion](../2026-12-06-order-300-37-38-h80-no-exceptional/PROOF.md) give 80 highs of degree 38 and 220 lows of degree 37. Use the rank-five projector Gram matrix \(P=Q^2-10Q-4J\), where \(Q=40I-L\). Write \(p_x\) for each vector; \(\|p_x\|^2=18\) on highs and 12 on lows. The frame operator of the vectors is 816 times the identity on their span. For a high \(x\), the sum of the pairings to all its neighbors is \((38-6)18=576\), and its mixed degree \(k\) is even and at most 26.

## Weights 29 and 30

As in the [216-high proof](../2026-12-06-order-300-37-38-h216-final/PROOF.md), a host with attachments has weight at most 24; a pure host has weight at most 30 by the adjacent high codegree bound 28. The weight-29 argument from that proof, replayed here, depends on the host's own groups and not on the total number of lows. For weight 30 all 30 clique vectors coincide with a vector \(p\); distinct clique highs cannot share a low. Each high needs mixed pairing sum at least 54, since the clique gives 522 and other high neighbors contribute nonpositively. Their distinct lows number at most 220, so the frame sum at \(p\) is at least \(30\cdot18^2+(30\cdot54)^2/220>816\cdot18\), a contradiction.

## Weight 28: centered projector moment

A weight-28 host is pure, giving a clique of 28 highs. The [weight-28 local calculation](../2026-12-06-order-300-37-38-h216-final/PROOF.md) gives that each low meets at most three clique highs and each clique high needs mixed pairing sum at least 122. These two conclusions do not use the number of lows. For an ordinary incident edge its port weight \(A\) satisfies \(A+k=12\) with \(A\ge1\); since \(k\) is even and \(14k\ge122\), necessarily \(A=2,k=10\). The sum of all 280 incident mixed pairings is therefore at least 3,416.

Write \(p_i\) for clique vectors, \(z=\sum_i p_i/28\), and \(\mu=\|z\|^2\). Their Gram matrix has diagonal 18 and off-diagonal 16 plus extra common neighbors beyond the 26 inside the clique. For a given clique high, the extra common highs across all its clique pairs total at most \(A-1=1\), and extra common lows at most \(2k=20\). Thus
\[
16+2/28\le\langle z,p_i\rangle\le16+23/28,
\quad 16<\mu<17.
\]
Let \(r_y\) be the number of clique neighbors of low \(y\), \(a_y=\langle z,p_y\rangle\), and \(W=\sum_y r_y a_y\). The clique alone contributes at least \(28\mu^2\) to the full squared pairing sum by Cauchy–Schwarz, so
\[
\sum_y a_y^2\le \mu(816-28\mu)\le 5888.
\]
Also \(\sum_y r_y=280\) and \(r_y\le3\), hence \(W\le\sqrt{840\cdot5888}<2224\).

For a clique high let \(c_i=\langle z,p_i\rangle/\mu\); write \(p_i=c_i z+u_i\) and \(p_y=a_yz/\mu+v_y\) with both residual vectors orthogonal to \(z\). The mean of the \(c_i\) is 1 and their range has length at most \(21/(28\mu)\). Any real variable supported on an interval of length \(b\) has variance at most \(b^2/4\), since its mean squared deviation is no larger than its mean square distance to the interval midpoint. The parallel correction over mixed incidences, \(\sum_{i\sim y}(c_i-1)a_y\), is consequently bounded in absolute value by
\[
\sqrt{280(21/(56\cdot16))^2\cdot3\cdot5888}<53.
\]
The squared transverse norm on the high side, counted over incidences, is \(10\sum_i\|u_i\|^2\le10\sum_i\|p_i-z\|^2=280(18-\mu)\le540\). On the low side it is
\[
\sum_y r_y\|v_y\|^2=3360-\frac{\sum_y r_y a_y^2}{\mu}
\le3360-\frac{W^2}{280\cdot17}.
\]
Therefore the total mixed pairing sum is bounded above by
\(W+53+\sqrt{540(3360-W^2/4760)}\). For \(W\le2224\), the term without 53 is at most 3344: square after moving \(W\) to the right; the difference \((3344-W)^2+540W^2/4760-540\cdot3360\) decreases on \(( -\infty,2224]\) and is positive at 2224. The resulting upper bound 3397 contradicts 3416.

## Consequences for all highs and the low-vector span

If a high had mixed degree at most ten, it would have at least 28 high neighbors. It cannot be an attachment: the opposite root would be nonadjacent and share all of those neighbors, exceeding 22. It is an ordinary marked edge. The [88-mode enumeration](../2026-12-06-order-300-37-38-h216-final/PROOF.md) and all 78 separating certificates apply with the same inputs: total high/low population is not assumed by those tests. The ten remaining modes require a host of weight 28, 29 or 30. All have just been excluded. Therefore the full even mixed degree is at least twelve at every high.

If the low vectors failed to span, there would be a nonzero vector in the least-positive eigenspace supported on the highs (take the pairing vector with a nonzero frame vector orthogonal to every low). On the highs its eigenvalue equation is \(A_H f_H=32 f_H\). But \(A_H\) has maximum row sum at most \(38-12=26\), contradicting the equation at a coordinate of maximum absolute value. Thus the low vectors span. No claim of full exclusion is made.
