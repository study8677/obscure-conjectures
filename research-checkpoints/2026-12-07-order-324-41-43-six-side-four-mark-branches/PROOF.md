# Four-mark gauge extension and exact branch certificates

Use the [six-side level-nine exclusion](../2026-12-07-order-324-41-43-six-side-level-nine-excluded/PROOF.md) and its signed gauge and count model. The ordinary bipartite host has side sizes \(s,6\), \(v=s+6\ge28\), \(N\) edges, and weighted degrees \(k,45-k\), where \(k\) is 10 or 11. The ambient positive Gram dimension is 84; the common vector \(P\) has squared norm \(36/5\); the frame eigenvalues are 45,41,9. The low gauge \(z\) has at most four marks. Write \(m\) for their number, \(A,B\) for signed sums, \(S=A-B\), and \(\sigma\) for the sign vector (+ on X, − on Y). Its projection to the host incidence span is \(z-(S/v)\sigma\). The residual \(r\) has squared norm \(4-m+S^2/v\).

## A useful one-dimensional extension

Take a low anchor \(a\) with four marks and \(S_a\ne0\). Then \(w=(\sqrt v/S_a)r_a\) is a unit vector orthogonal to the incidence span. Adjoin it and identify it with \(\sigma/\sqrt v\), obtaining an isometric \(v\)-coordinate space \(W\). The anchor projects to exactly its raw gauge in \(W\). The projection of \(P\) onto \(W\) has a common coordinate \(u\) on X and \(1-u\) on Y, because all host edges have charge one and the host is connected. Its charge on the anchor gives \(u=(1-B_a)/S_a\); require \(su^2+6(1-u)^2\le36/5\).

For an arbitrary low \(b\), the full dot with \(a\) minus their raw gauge dot is an integer:
\[
I_b=\frac{S_a}{\sqrt v}\langle w,r_b\rangle-\frac{S_a S_b}{v}.
\]
This holds even for the diagonal anchor pairing, where it is zero.

If \(|S_a|=2\), Cauchy yields
\[
|I_b|\le 2\sqrt{(4-m+m^2/v)/v}+2m/v<1
\]
for \(v\ge28\) and \(0\le m\le4\). Each outside high lies orthogonal to the incidence span and its dot with the anchor has magnitude at most \(\sqrt{8/v}<1\), so it is also orthogonal to \(w\). Consequently every low projects to its raw gauge and every outside high projects to zero. From \(\sum g=45P\), the X-coordinate sum at each host site is \(45u=k\), using the weighted-degree equation. But \(2u\) is integral from the anchor, and \(2k/45\) is not. This excludes all four-mark types with \(|S|=2\).

If \(|S_a|=4\), write \(J=(4/S_a)I_b\) for a low. Its projection in \(W\) is \(z+J\sigma/4\). If \(|J|\ge2\), the coordinate along \(w\) would have magnitude at least \((v/2-m)/\sqrt v\), exceeding the bound from \(4-m+m^2/v\) since \(v>16\). Thus \(J\in\{-1,0,1\}\). For an outside high, the raw gauge is zero and \(J\in\{0,\operatorname{sgn}S_a\}\) because its dot with the anchor is an adjacency bit. Write \(D=36/5-su^2-6(1-u)^2\) for the remaining common squared norm and \(C=(su-6(1-u))/4\). The low's \(W\)-energy and remaining charge are
\[
e'=m+JS/2+vJ^2/16,\qquad x'=1-uA-(1-u)B-CJ .
\]
For an outside high they are \(vJ^2/16,1-CJ\). Keep only \(x'^2\le D(4-e')\) for a low and \(x'^2\le D(2-e')\) for an outside high, with nonnegative residual norms.

Projection of the sum of all vectors onto X sites gives \(\sum J=4(45u-k)\), with the sum over lows and outside highs. On the \((84-v)\)-dimensional orthogonal complement of \(W\), the frame has trace at least \(9(84-v)+5D\); this follows from \(F\ge9I+5PP^\mathsf T\). Its squared-charge moment lies between \(9D+5D^2\) and \(41D+(5/9)D^2\). After the host's \(2N\) trace, the projected energy sum over lows and outside highs is at most \(196-2N+9v-5D\).

## Common co-mark bounds

A positive X and positive Y mark can co-occur only on a missing host edge (a present host edge would have dot two). For its two-site vector \(e_i+e_j\) of norm squared two, each such low has dot two, independent of the gauge correction. The sum of \(M\) such low vectors has squared norm at most \(M(M+3)\), giving \(2M^2\le M(M+3)\) and \(M\le3\). Hence the total number of positive XY pairs across all low gauges is at most \(3(6s-N)\). For a same-side pair on Y, use the co-mark bound of the previous six-side screen: dot with the projected two-site vector is at least \(2-8/v\), with the correction removed by projecting off \(P\) as in that proof. This calculation needs only that the two particular marks are positive whenever counted, not that the site never carries a negative mark. The direct two-site Cauchy bound is at most five for \(v\ge28\), so the screen's sharper cap \(c_Y\) yields total at most \(15c_Y\) for YY positive pairs.

## Exact coverage and exclusions

First use the no-\(|S|=2\) result, the anchor's norm bound for any four-mark \(|S|=4\) type, the ordinary projection and charge moments, and the two co-mark bounds. The 15 direct contradictions use unrestricted multipliers on the total low count and signed X/Y sums, and nonnegative multipliers on the greater-than bounds (upper bounds are negated). Each listed integer dual has nonpositive dot with every column and positive dot with the required right hand side.

For each remaining profile split into a no-nonzero-four-mark branch and one branch for each admissible anchor pair \((u,\operatorname{sgn}S_a)\). The no-anchor case uses the ordinary projection inequalities with the forbidden four-mark types removed. An anchor case uses the extended projection formulas above, with equality rows for total low count, outside high count, signed X and Y gauge sums, and total \(J\). Its inequalities are the projected energy upper bound, the two squared-charge-moment bounds, at least one anchor, and the two co-mark bounds. The candidate anchor must have \(m=4\), \(S=4\operatorname{sgn}S_a\), \(uA+(1-u)B=1\), and \(J=0\). This list is a relaxation of a true realization, so a dual contradiction suffices.

The verifier checks every stored exact integer dual against the reconstructed columns and only eliminates a profile by branching when **all** its admissible branches have certificates. It closes 467 further distinct parameter keys. Including both steps, 915 parity-tagged profiles are removed; the remaining 1,008 are necessary profiles only. The three level-eleven rows all have \(s=22\), even degree parity, and \(N=100,102,104\).
