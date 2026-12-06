# Host weight at most 20 in the 80-high degree-37/38 spectrum

Use the notation of the [large-host checkpoint](../2026-12-06-order-300-37-38-h80-no-large-hosts/PROOF.md): \(P=Q^2-10Q-4J_{300}\) is 816 times the least-positive projector, with squared Gram norms 18 and 12 at highs and lows. The pairing sum at each high against its full neighbor set is 576. Every high has even mixed degree \(k\ge12\), at most 26, and every mixed edge has integer pairing at most 14. The mixed edge codegree cap is 23; the low edge/nonedge codegree caps are 20/16.

## Pure hosts of weights 21 through 26

Write \(J\) for host weight in this proof. Its \(J\) highs form a clique with \(Q\)-Gram matrix \(I+J_J\), with \(J_J\) the all-ones matrix. A low incident with \(r\) of them has squared projection norm \(r-r^2/(J+1)\le3\), and \(r\le24\) by the mixed edge codegree cap. Call a low heavy if \(r\ge4\). The preceding inequalities give the minima \(r_0\) in the certificate. A pair of heavy lows has at least \(2r_0-J>16\) common highs, so the heavy lows form a clique. If there are \(h\ge2\) such lows, a pair shares at least \(2r_0-J+h-2\) common neighbors. Since 20 is the low edge codegree cap, \(h\le\max(1,22-2r_0+J)\) in all cases.

Consider a high in the host, whose port has weight \(A\ge1\) and whose mixed degree is \(k=40-J-A\). Within the clique each neighbor contributes \(J-12\) to the pairing sum, plus any extra common highs or lows. Extra common highs over its clique pairs count the base triangles through this edge, at most \(A-1\). Extra common lows are at most \(2k+h(J-3)\): each nonheavy neighbor meets at most two other clique highs, and each heavy neighbor meets at most \(J-1\). Outside the clique each of its \(A-1\) high neighbors pairs by at most \(29-J\). Indeed, that pair has at most \(A-1\) common highs through the port or a base triangle and at most \(k\) common lows, so its pairing is at most \(A-1+k-10=29-J\).

Subtracting these upper bounds from 576 gives the required mixed contribution at least
\[
576-(J-1)(J-12)-(30-J)(A-1)-2k-h(J-3).
\]
The certificate enumerates each even \(k\) from 12 to 26 with \(A\ge1\) and checks that the lower bound exceeds \(14k\). Thus these pure hosts are impossible.

## Pure host of weight 27

Only the port \(A=1\) and \(k=12\) are possible, and every low meets at most three clique highs by the same norm test. There are no high neighbors outside the clique and no base triangles. The high clique gives at most \(26\cdot15+2k\) at each high, making the total mixed sum at least \(27(576-26\cdot15-24)=4374\).

Apply the same centered-moment decomposition as in the [weight-28 proof](../2026-12-06-order-300-37-38-h80-no-large-hosts/PROOF.md). With \(z\) the clique mean and \(\mu=\|z\|^2\), the clique row means lie in \([15+3/27,15+27/27]\), since the diagonal is 18 and each row has at most 24 extra common lows. Thus \(15+3/27\le\mu\le16\). For low \(y\) let \(a_y=\langle z,p_y\rangle\) and \(r_y\) be its clique incidence. The frame gives \(\sum a_y^2\le\mu(816-27\mu)\le816^2/108\). Therefore \(W=\sum r_ya_y<2449\), since \(r_y\le3\) over 324 incidences. The parallel correction with coefficients \(c_i=\langle z,p_i\rangle/\mu\) is less than 74 in absolute value, by the interval variance bound with interval length at most \(24/(27\cdot15)\). The sum of squared orthogonal high residuals over incidences is at most \(12(27(18-15)-3)=936\), and for the lows it is at most \(3888-W^2/(324\cdot16)\). Cauchy–Schwarz and the same squared, decreasing quadratic test now give
\[
W+\sqrt{936(3888-W^2/5184)}\le4050
\quad (W\le2449).
\]
Adding the parallel correction gives an upper bound 4124, contradicting 4374. The exact constants and the quadratic test are replayed by the script.

## Attached hosts of weights 22 and 24

An attached host has even weight at most 24, by parity of the attached high's mixed degree \(40-J\) and the high nonedge codegree bound. At such a host the incident roots use one host coordinate and external coordinates that each support a pair of opposite attachments or a single ordinary edge. Any low's host coordinate \(t\) satisfies \(2t\in\{0,1,2\}\) by the pair of attachment roots. A low meeting an attached root needs \(t=1/2\) or \(1\). If \(t=1/2\), every used coordinate is a half-integer, so the squared norm is at least one quarter of their number. For weight 24 there are at least 13 used coordinates, impossible. At weight 22 there are at least 12; equality requires every root attached, giving exactly 11 opposite pairs. Then the norm three is exhausted on these coordinates and the low meets exactly one from each pair, violating even full mixed degree. If more than 12 coordinates are used the norm already exceeds three.

For \(t=1\), every attached root has pairing one and each missed ordinary root requires a distinct external coordinate of absolute value one. Since the host consumes one unit of squared norm, at most two ordinary roots can be missed. Any two lows meeting a fixed attached high thus share at least \(J-4\) high neighbors. Since \(J-4>16\), these lows form a clique and there can be at most \(26-J\) of them by the low edge cap 20. But an attached high has \(40-J\) low neighbors, contradiction.

Combining with the earlier exclusion of weights 28 through 30 leaves no host of weight above 20. This does not eliminate every ordinary configuration.
