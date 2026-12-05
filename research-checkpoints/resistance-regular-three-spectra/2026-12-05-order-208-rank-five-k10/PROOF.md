# Eliminating k=6,8 and generalized-line k=10 in degrees 29/30

The [first order-208 checkpoint](../2026-12-05-order-208-first-floors/PROOF.md)
gives k even in [6,18] at a high, its m=30−k high neighbors,
and T=(684−k)/2 triangles. The high edge/nonedge and mixed-edge
codegree caps are 24/22 and 21. The exceptional-root tight-frame
bound already excludes k=6 and 8 in exceptional components.

## Ordinary marked edge

With endpoint weights a≤b, a+b=m+2. The earlier high-triangle
bound e≥T−21k restricts the possibilities to the four ordinary
size pairs printed for each k (6, 8, 10). Each has a≤4; hence
no attachments at the smaller host (such a host needs weight
at least 14), and no shared base neighbors. We therefore have
e=binom(a−1,2)+binom(b−1,2)−A, with A the number of opposite
attachment pairs at the larger endpoint. Because all high
degrees are even, a host with attachments has even weight; its
weight is at most 24 by the high nonedge cap.

The mixed triangle count is c+l=T−e, where c is the sum of the
k low masks' sizes within the high neighborhood and l counts
edges among these lows. Separate the k lows into t large and
k−t small. If each small meets at most a+1 high neighbors of the
mark, the required mixed count is at most
(21t+(a+1)(k-t)+inom{k-t}{2}).
Indeed summing each large low's own mixed-edge codegree cap
counts every edge involving a large low at least once, as well
as its whole high mask. The remaining small-low edges are
bounded by the displayed binomial.

For A=0, the b-host is a pure star. Let s be the number of
star vertices that a marked low touches. Its projection norm
squared is s−s²/(b+1)≤3 and s≤22 by the mixed codegree cap.
Call it large when s>3; otherwise its high mask contributes
at most two from the star and a−1 from the other endpoint.
The marked high and each of its b−1 star neighbors have at
least b−2 common highs, so each such neighbor can belong to
at most 24−(b−2) of the marked low masks. Summing this capacity
over the star bounds t by the value in the certificate, using
the minimum possible s−1 of a large low.

For A>0, use the orthonormal coordinate model of the
[ordinary order-204 checkpoint](../2026-12-05-order-204-closed/PROOF.md).
A low touching the marked edge has endpoint coordinates summing
to 1. Its coordinate at the attachment host is 0, 1/2 or 1
as determined by the two products 0/1 against each opposite
attachment pair. If it is 1/2, every coordinate of its
projection on the local coordinate space is ±1/2, including
the two centers, the ordinary leaves, and the A attachment
directions. There are m+2−A such coordinates, so its squared
norm exceeds 3 in each case checked. If it is zero, the small
endpoint coordinate is 1 and each selected big ordinary leaf
costs one in squared norm. There are at most two such leaves
and a−1 small leaves, giving high mask size at most a+1.
If it is 1, the low meets both members of every opposite pair.
Any one such pair already has b−2 common highs, so there are
at most 22−(b−2) of these large lows. The certificate verifies
that the mixed count bound fails for every permissible A.

## Marked attachment

Such an attachment has host weight w=m+2. Its opposite has
m common highs with it; this is already more than 22 for k=6.
For the other k, write the attachment root as e₀+e_j. A low
touching the mark has host coordinate 1/2 or 1. With coordinate
1/2 it must choose one attachment per pair, and the ordinary
leaf coordinates are ±1/2. Its squared projection norm on this
host is (w+1−A)/4, where A is the number of pairs at the host.
With coordinate 1 it is common to the opposite pair, so there
are at most 22−m such lows.

At k=8, w=24; since A≤12 no low can have coordinate 1/2,
and zero can have coordinate 1. At k=10, w=22, coordinate
1/2 requires A=11, i.e. a pure cocktail-party host; otherwise
there are at most two lows. For a pure host the marked high
neighbors induce a cocktail-party graph on twenty vertices and
contribute 180 triangles. A low with coordinate 1/2 meets ten
of these twenty; one with coordinate 1 meets all twenty and
can have at most one low neighbor among the marked lows
(by the mixed cap). If t≤2 lows are of the latter kind,
their total high mask size is 100+10t, and the low edges are
at most min(45,binom(10−t,2)+t). The three allowed values of
t all give fewer than the required T−180=157 triangles.

Thus k=6 and 8 are excluded outright, and only exceptional
components may host k=10. E7, realized as the E8 subsystem
perpendicular to a fixed root, has 32 neighbors with dot
product 1 at every marked root, as checked exactly in the
script; these form opposite pairs, so at most sixteen can
be selected. E6 is a subsystem of E7. Since k=10 requires
twenty high neighbors, only E8 can host it.
