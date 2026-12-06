# A split moment screen at host weight eleven

The [preceding host result](../2026-12-06-order-315-27-28-a5-host11-ports-at-most-three/PROOF.md) shows that all eleven highs in a weight-eleven host have the same \(P\)-vector and that there are at most three other-port weights equal to three. All other ports have weight one. We exclude one, two and three, leaving only pendant ports at that host.

Write \(t\) for the number of weight-three ports, \(\ell=11-t\) for the number of pendant ports. In a low outside the clique, write \(u,v\) for its incidences to the pendant and weight-three groups, and \(r=u+v\). When \(t>0\), the preceding proof excludes \(r=5,6,7\). The dot \(x\) with the common \(P\)-vector obeys the same mixed bounds as before. An outside high has either zero clique incidences or one (to a weight-three port), with the same bounds for \(x\) as before.

Use the following features on a low:
\[
 (1,0,u,v,u(u-1),v(v-1),uv,0,ux,rx,x,x^2).
\]
For an outside high use \((0,1,0,0,0,0,0,r,0,rx,x,x^2)\). Their total must equal
\[
 (196,108,18\ell,16t,10\ell(\ell-1),10t(t-1),10\ell t,2t,156\ell,1716,-132,3216).
\]
Each high has mixed degree 18 or 16 in the respective groups. Every pair of clique highs has exactly ten common lows, which gives the three pair moments. Each pendant high has all its outside neighbors low, with \(P\)-neighbor sum outside the clique 156, so the sum of \(ux\) on lows is \(156\ell\). The \(2t\) outside high incidences and remaining moments are those already derived for the unsplit certificate.

For \(t=1,2,3\), the replay constructs all allowed feature columns and checks the corresponding integer separator's nonnegative pairing with each allowed column and strictly negative pairing with the target. The target pairings are \(-256,-502,-168\). Consequently there are no weight-three ports at a weight-eleven host. Such a host must be an entire connected component of the high graph, a clique with eleven highs. The full spectral row remains open.
