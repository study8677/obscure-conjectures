# No digons at odd orders 661–667

Let \(n\in\{661,663,665,667\}\). Draw every circle whose diameter joins two distinct vertices of the regular \(n\)-gon. This is the arrangement in [OEIS A359009](https://oeis.org/A359009), not the arrangement of polygon edges, nor a count of intersecting circle pairs. A face is a connected component of the complement of the circles. A regular edge is a connected component of its boundary at points that lie on one carrier circle and are not marked polygon vertices. A digon has two such edges. We prove there are none, without excluding the unbounded face by definition. The calculation below concerns just these 4 orders. The original odd-order zero claim has a prior counterexample at order 235 ([Shubham Phal's Lean submission](https://github.com/lefttosolve2/open-math-agents/pull/225166)). This supplement excludes only the odd orders listed above and is not a new refutation of the original conjecture or a proof of the second-smallest exceptional order.

## 1. The exact polygon

Use twice the original Euclidean coordinates. For unit vertices \(a,b\), the doubled carrier has center \(a+b\) and radius \(|a-b|\); the marks are the doubled vertices.

Each JSON certificate has integers \(K,l,u,S\), with \(K,S>0\) and \(0\le l\le u\le K\). Set
\[
 W(t)=K^2-t^2+2iKt,\qquad z(t)=W(t)/(K^2+t^2).
\]
The opposite exact signs of \(\Im W(l)^n\) and \(\Im W(u)^n\) give \(t\) in the bracket with \(\Im z(t)^n=0\). On the bracket the real part of \(z(t)\) decreases and the imaginary part increases (differentiate the rational functions). Cross-multiplied endpoint inequalities prove the initial enclosure for \(S z(t)\). Row zero encloses \(S\), and for every \(j<n\) the interval product of rows \(j,1\) is contained in \(S\) times row \(j+1\). By induction row \(j\) encloses \(S z(t)^j\). The last row has positive real lower bound. As \(|z(t)|=1\), we get \(z(t)^n=1\). All intermediate rows have real upper bound below \(S\); no earlier power is 1. The powers thus give exactly the regular polygon. These statements are formalized in [the root checker](lean/GenericRootCertificate.lean).

The half-step root is \(\eta=-z(t)^{(n+1)/2}\). The separately checked table of boxes for \(\eta^j\), \(0\le j\le n\), proves adjacent real parts are strictly decreasing and all interior imaginary parts are positive. This also identifies the half-step as the usual positive \(e^{\pi i/n}\): its arguments advance by an odd multiple of \(\pi/n\), and a multiple greater than 1 exits the open upper half-plane before index \(n\). The checked value \(\Re\eta^3\) is positive, so by the strict ordering \(\Re\eta^2\) is also positive.

## 2. A digon gives two common corners

At a regular point, a small rectangle meets only its carrier. Writing the local circle as a graph shows that the two sign patches are connected. Along a connected regular carrier component, being on the frontier of a given face is then both open and closed. The singular points on each carrier are finite (two different circles have at most two common points); regular frontier points approach each singular frontier point along the boundary arcs of its local sectors. Thus two edges cover the frontier on at most two supports. The supports must differ. If the entire frontier lay on one circle, the face would be relatively open and closed in the side containing it. Both sides of a circle are connected, so the face would be that entire side. Another diameter circle through one of its endpoints crosses this circle transversely, so both sides contain points of another carrier and neither can be a face. Each regular edge has two different endpoints: the singular set on a carrier includes its two antipodal marks, and on either punctured semicircle the regular components are gaps of a finite set in an open interval. At an endpoint belonging just to its own support, at least one other carrier passes through it. Transversality forces any adjacent sector bounded by the first support to have frontier on a second support near that endpoint. Hence both endpoints belong to both supports. This gives precisely two common corners and on each support an open connected arc free of other carriers and marks. See [the generic topological argument](lean/GenericOddTopology.lean), which derives the conclusion from the two-regular-edges condition without boundedness.

Here is the odd-order transversality used above. For two chord pairs \((a,b),(c,d)\) put \(r=|a-b|^2\), \(s=|c-d|^2\), \(D=|a+b-c-d|^2\), and \(Q=r+s-D\). Tangency of distinct nonconcentric circles gives \(Q^2=4rs\). Modulo 2 in \(\mathbb Z[z(t)]\), every sum of two distinct roots is a unit: for any nonidentity \(n\)th root \(w\), \((1-w)\sum_{j=0}^{n-1}(n-1-j)w^j=n\), and \(n\) is odd. This quotient ring is nonzero since a rational algebraic integer is an integer. Expanding with \(\overline a=a^{-1}\) (and likewise for the other roots) gives
\[
 abcdQ\equiv(a+b)(c+d)(ab+cd)\pmod 2 .
\]
Since \(Q^2\equiv0\), we must have \(ab=cd\). Rotate by a root whose square is \((ab)^{-1}\) (squaring is bijective for odd \(n\)); both pairs are conjugate pairs. A common tangent point on their line of centers would therefore be equality of two values \(2(\Re v+\Im v)\), after choosing a conjugate within each pair. Unit vectors with equal coordinate sum have equal or interchanged coordinates, since the sum and squared norm determine their product. Interchanged coordinates would give \(vw=i\), impossible in an odd-order root group. Equality means the pairs and circles coincide. Concentric distinct circles are disjoint. This proves the required transversality.

## 3. A small corner distance and a finite set of labels

Each label has a unique short cyclic direction of length at most \((n-1)/2\). Put the shorter label first, rotate to length \(d\) starting at vertex 0, and write the longer length as \(e\) starting at \(k\). Midpoint reflection of the first chord replaces \(j=2k+e-d\pmod{2n}\) by its negative, so choose \(0\le j\le n\) with parity \(d+e\). There are exactly \(\lfloor(n-p)/2\rfloor+1\) ordered slots, \(j=p+2i\) where \(p=(d+e)\bmod 2\). The second start is \((j+d-e)/2\pmod n\). The physical arc-and-corner data survive rotation and reflection, not merely the radius parameters. The Lean reduction is in [the normalized witness lemma](lean/QuarterGapClosure.lean).

On a carrier of \(a,b\), the point \(a+b+(a-b)w\) for a vertex ratio \(w\) belongs to a carrier of \(a,aw\), since subtracting its center gives \(b(1-w)\) of length \(|a-aw|\). At \(w=1\) the point is the mark \(2a\); the only omitted position in this family is \(w=b/a\), where that circle is the original carrier. The family with \(a,b\) exchanged lies on the opposite-parity half-step indices. If the short oriented label has length \(d\), the two omitted positions are \(2d\) and \(n-2d\) in half-step indices. We can conservatively omit their antipodes as well. Modulo \(n\), both residues lie strictly between \(0\) and \(n\); cyclic adjacency would force \(4d=n-1\) or \(4d=n+1\). For odd \(n\), the unique short length where adjacency is possible is \(\lfloor(n+1)/4\rfloor\). Thus two consecutive half-step positions cannot both be omitted when \(d\) is not that length. In the exceptional case three consecutive positions still cannot all be omitted. Any regular connected arc is therefore in a gap of at most \(g(n,d)\) half-steps, with \(g(n,d)=3\) for \(d=\lfloor(n+1)/4\rfloor\) and \(g(n,d)=2\) otherwise. Put \(c=\Re\eta^{g(n,d)}>0\). To see the squared inequality directly, express both corner radial unit vectors as nonnegative combinations of the bounding unit rays. Each combination's coefficients sum to at least one by the norm inequality. Expanding the mutual dot product gives at least \(c\), so their squared separation on a carrier of radius \(r\) is at most \(2r^2(1-c)\). The [two-position cutoff](lean/QuarterGapShortChord.lean) and [three-position cutoff](lean/GenericGridBound.lean) verify the two cases.

Let \(r=2\Im\eta^d\), \(s=2\Im\eta^e\), \(P=2\Re\eta^d\), \(Q=2\Re\eta^e\). The center distance squared at phase \(j\) is \(D=P^2+Q^2-2PQ\Re\eta^j\), increasing along the slots since \(P,Q>0\). Subtracting the two circle equations in a frame along their center vector gives squared corner separation \(L^2\) with \(DL^2=4Dr^2-(D+r^2-s^2)^2\). In particular a genuine pair must obey
\[
 (s-r)^2\le D\le(s+r)^2,\qquad
 2Dr^2(1+c)-(D+r^2-s^2)^2\le0.
\]
For every \((d,e)\) a packet supplies four integer cut indices \(l\le m\le k\le h\). The last dropped slot before \(l\) fails the lower bound on \(D\), and the first dropped slot at \(h\) fails its upper bound, whenever those slots exist. Between \(m\) and \(k-1\) both end values of the displayed concave quadratic in \(D\) are strictly positive, hence the whole interval fails the second condition. The surviving slots are exactly those that must still be examined: \([l,m)\cup[k,h)\). The [cut soundness proof](lean/QuarterGapCut.lean) uses only verified interval operations and ordering, not a floating search.

## 4. The residual certificates are exhaustive

For each surviving slot the arithmetic verifier recomputes its two normalized labels. The following exclusions cover the supplied cases:

- **Identical labels:** a digon's supports must differ.
- **Grid blocker:** after swapping the two carrier labels if the certificate uses the right-hand carrier, two singular points on the first carrier have strictly opposite powers for the second circle. Restricted to the first circle, that power has a linear zero line through the two corners. The points are consequently in the two different open arcs between the corners. Any connected regular arc approaching both corners must traverse one entire such arc and would contain a singular point, a contradiction.
- **Third carrier:** its powers at the two corners have opposite signs. To check this without choosing a square-root branch, take centers \(A,B,C\), squared radii \(r,s,t\), \(U=B-A,V=C-A,D=|U|^2,E=D+r-s\). Resolve the corner in the basis \(U,U^\perp\). Multiplying the two powers and clearing the positive denominator \(D^2\) gives
  \[
  \big[D(r+|V|^2-t)-E(U\cdot V)\big]^2
   -(4Dr-E^2)(U\times V)^2.
  \]
  A strictly negative upper bound proves opposite signs. That forces a zero of the third power on a connected regular arc joining the corners in closure, which cannot happen. A carrier equal to one of the first two would give zero powers, so the certificate also proves it is a third carrier.

All cases are closed:

| Order | Length pairs | Normalized positions | Identical | Grid | Third |
|---:|---:|---:|---:|---:|---:|
| 661 | 54,615 | 18,077,565 | 330 | 36 | 6 |
| 663 | 54,946 | 18,242,072 | 331 | 42 | 2 |
| 665 | 55,278 | 18,407,574 | 332 | 39 | 11 |
| 667 | 55,611 | 18,574,074 | 333 | 44 | 2 |

The [residual exclusions](lean/GenericResidualChecks.lean) and [closure](lean/QuarterGapClosure.lean) prove that a hypothetical digon induces a surviving key, whose explicit witness is impossible. The order-specific Lean files verify coverage as a list equality for each row. The integer replayer separately checks every supplied packet; in particular, deleting a residual key or changing a cut to hide a candidate makes the structural coverage or sign checks fail unless the altered cut has its own valid strict proof. No inference is made about unsupplied orders.
