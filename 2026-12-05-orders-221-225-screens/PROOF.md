# Screens and two excluded orders

The two independent arithmetic enumerators from the
[preceding checkpoint](../2026-12-05-orders-216-220-screens/PROOF.md)
produce identical rosters, with sizes 2, 8, 0, 21 and 34
at 221, 222, 223, 224 and 225. The order-222 rank-one and rank-two
integer screens exclude both integer candidates. The six quadratic
candidates fail the nonsquare projector-diagonal test. Thus 222
and 223 have no candidates. The later ledgers record the reductions
at 224 and 225, not putative graphs. In particular the local screen
and host screen leave seven candidates at 224 and thirteen at 225.

## The order-221 high-graph screen

The arithmetic roster at 221 contains only the integer degree
patterns 28/32 and 30/32; the largest root is 34. Thus the induced
high graph has a norm-two Gram realization, as in the preceding
checkpoint. Its generalized-line possibilities are an ordinary
base edge with endpoint weights A≤B or an attached root; exceptional
components have root type E6, E7 or E8. The codegree and triangle
tests are the same as in the preceding checkpoint. For degree
28/32, all ordinary, attachment and exceptional possibilities
fail every local mode. For degree 30/32 the E6 and E7 frame
bounds already fail, but E8 passes the raw numerical bounds at two
mixed degrees.

E8 is excluded by the
[integral component center argument](../2026-12-05-order-216-only-min-e7/PROOF.md),
with largest Gram eigenvalue 34 and all nonconstant Gram
eigenvalues at most 31. In detail the shared center u has square
norm (Q=221/34), and a projected center z with square norm q
has (0<q<Q), since an E8 component has at most 36 roots by the
symmetric-tensor bound and there are 107 highs. In the direction z,
the frame sum of squared products is at most
(31q+3q^2/Q<34q), whereas the sum of the products is (34q).
For E8, z is in the integral self-dual lattice and all vertex
products with z are integers. Their squares cannot sum to less
than the products, a contradiction.

The surviving ordinary modes (A,B,k) are (2,26,6), (2,25,7),
(2,24,8), (1,22,11), and (1,21,12). Only a host of weight 22
can carry attachments. In particular, for each of the first
three ordinary modes, the B−1 large-side neighbors are ordinary
and each shares at least B−2 highs with the mark. The high-edge
codegree cap 24 permits at most 24−(B−2) common lows per such
neighbor. For small-side neighbors the bound is k. The script
adds these bounds and the upper bounds on high-only and two-low
triangles and obtains fewer than the required 360−k for each
of the first three modes. Hence every remaining ordinary high has
a small endpoint of weight one. The high graph splits into hosts,
each of size 21 or 22, with missing pairs only from attachments
(and only at size 22). The 107 highs give the unique population
(107=3\cdot21+2\cdot22).

## Strong mixed incidences exclude the remaining order-221 spectrum

For this spectrum the smallest-root projector Gram B has
diagonal 16 at highs and 10 at lows. Its high-high edge codegree
cap is 24 and its mixed-edge codegree cap is 18. For a mixed edge
the B product is codegree minus 6. Call a mixed incidence
strong when its codegree is 17 or 18, so the B product is at least
11. A low cannot have strong incidences in two distinct hosts:
for highs x,y from different hosts their codegree comes only
from shared lows, at most 12, so their B product is at most 8.
The square of the low's product with x+y would be at least
(22^2=484), whereas Cauchy–Schwarz gives at most
(10(16+16+2\cdot8)=480).
Thus the sets of strongly incident lows at different hosts
are disjoint.

At each high, let e count high-only triangles, c triangles
with one other high and one low, and l triangles using two lows.
The sum of mixed-edge codegrees at that mark is (c+2l), which
equals (2(T-e)-c), since (T=e+c+l).

* In a K21 host, (k=12,T=348,e=190). Each other high shares
  19 highs with the mark and thus at most five lows. So (c\le100).
  The mixed-edge cap forces (c+2l\le216), and the above equality
  gives (c+2l\ge216). Every mixed edge is strong, and every
  pair of highs shares exactly five lows. If r denotes a low's
  number of incidences into the host, then (sum r=252) and
  (sum r^2=252+2\cdot5\binom{21}{2}=2352). Cauchy–Schwarz
  requires at least 27 positive r, and equality would require
  all positive r to equal (252/27), not an integer. Thus at
  least 28 distinct lows are strong in this host.
* In a size-22 host, let t be the number of opposite attachment
  pairs. For an ordinary high (T=349,e=210-t). Its ordinary
  neighbors share 20 highs, and attached neighbors share 19.
  So (c\le4(21-2t)+5(2t)=84+2t) and (c+2l\ge194).
  The eleven mixed edges are at most 16 when not strong and at
  most 18 when strong, so there are at least nine strong edges
  per ordinary mark. If t=0, sum the strong incidence counts r
  over lows to get (I\ge198). Each high pair shares at most
  four lows, so (sum r^2\le I+2\cdot4\binom{22}{2}=I+1848).
  Nineteen or fewer positive counts would imply
  (I^2\le19(I+1848)), false at 198 and strictly worse for larger
  I. Hence this host needs at least 20 strongly incident lows.
* For t>0, an attached high has (T=348,e=191-t) and
  (c\le5(22-2t)+6(2t-2)=98+2t), as ordinary and other
  attached neighbors share at least 19 and 18 highs respectively.
  Hence (c+2l\ge216). Equality is forced, so all twelve mixed
  edges are strong and each adjacent high edge attains codegree
  24. Attainment means product 16 in B, so the identical-norm
  B vectors at the endpoints are equal. Two opposite attached
  highs therefore have the same B vector by using one of their
  twenty common high neighbors. Their nonedge codegree is
  (16+4=20), already accounted for by the twenty common highs.
  Their two sets of twelve low neighbors are disjoint. Thus
  this host needs at least 24 strongly incident lows.

Summing the disjoint populations of the five hosts gives at least
(3\cdot28+2\cdot20=124) lows, but there are only (221-107=114)
lows. (The lower bound exceeds the available count regardless of
the attachment choices.) This excludes the final order-221
spectrum and proves all three isolated exclusions.
