# Rank-six 17/18 spectrum at order 192: only ordinary line components

The spectrum considered here has positive roots 4, 12, 20 with
multiplicities 6, 38, 147, with 36 low vertices of degree 17 and 156
high vertices of degree 18. This is a partial restriction only.

The diagonal L³ identity gives 161-l equal to twice the high vertex's
triangle count, where l is its number of low neighbors. Thus l is odd.
For the Gram projector B=4(L²-32L+240I)-5J the squared norms are 3
and 19. A high row's total neighbor deficit is 4*19=76, every deficit
is nonnegative, and each low neighbor costs at least 19-7=12 by
the integer Cauchy–Schwarz bound. Therefore l is 1,3,5 and the
high internal degrees are odd, 17,15,13.

Use H=20I-L as a Gram matrix; its positive eigenvalues are 20,16,8,
and the low/high squared norms are 3 and 2, respectively. Its normalized row sum w pairs to
1 with each row and has squared norm 192/20=48/5.
Cocktail attachments are impossible: the difference unit direction
has high energy two, and its low energy is at most 10/4 since
the two vertices have at most five low neighbors each.
Thus the least-adjacency -2 classification gives ordinary line
graphs or exceptional components.

## Ordinary high components have l at least three

For an ordinary base the endpoint degree sum is 20-l, always odd.
Consequently every connected base is bipartite (degree parity changes
across each base edge). Bases of order at most 16 have no edge
of degree sum 19, so cannot have l=1.

In a larger connected bipartite base, use the integer-potential
variance argument from the order-187 large-bipartite checkpoint.
Each low row's edge indicator sums are represented by integer
coordinates nonzero at at most three vertices. Negative coordinates
can only be at leaves: degree at least three requires too many
other positive coordinates, and degree two needs two positive
neighbors of degrees at least 13, giving at least 24 high
neighbors after cancellation, above low degree 17.
Positive coordinates cannot exceed 1, as all neighbors would
be negative leaves and the base would have order at most three.

Each base leaf must be adjacent to a degree-14 vertex: the other
possible degrees 16 and 18 already create too many high-only
triangles. A degree-14 vertex can meet only vertices of degree
1 or 3: degree 5 creates 84 high-only triangles versus the
target 80. Edges incident to it then have high-only triangles
78 or 79, which exhaust their entire triangle budget. A low
row with a positive coordinate at a degree-14 vertex would
attach to at least twelve edges at that vertex, generating
mixed triangles at those edges, impossible. Thus no low
selects a leaf's neighbor, no negative leaf coordinate can
occur, and all low incidences are unions of at most three
independent stars.

With this nonnegative representation, d_u plus the number of
low rows selecting u is constant A on one part and B on the
other, with A+B=20. Both parts contain at least two vertices:
a star would have order 15 by the degree of its leaf neighbor,
contrary to the large-order assumption. The frame minimum 8
applied to differences of two coordinates on either side
gives 2A,2B>=16, hence A,B>=8. Consequently a leaf is
impossible in the larger base (its side constant would be
1+5=6). At an l=1 edge with endpoints of degrees a,b,
a+b=19 and A-a+B-b=1. The star triangle baseline is
binom(a-1,2)+binom(b-1,2)+(A-a)(a-1)+(B-b)(b-1).
At most two additional mixed triangles can come from the
other stars of that one low. The exact table checks this is
always below the required 80. Thus l>=3 in ordinary components.

## Exceptional components are impossible

The normalized center of a component of m high rows has squared norm
at least m/20, by Cauchy–Schwarz with the high component row sum. Thus
the total excess cost above 156/20 is at most 9.6-7.8=1.8.
An exceptional component of rank r has at most 21r/4 high rows
by the two Gram traces (diagonal 2, internal degree at most 17).
Its dual center norm is therefore at most 1.8+(21r/4)/20.
Exact dominant-weight and root-slice checks show that every
E6 center in range gives a slice of degree at most ten,
below the internal minimum 13. E7 norms in range are
3/2, 2 and 7/2; the norm-7/2 slice has degree 12, and
the other two have degrees 16 and 15. Thus before proving
more, all non-E8 components already have internal degree
at most 15 (E7) or l>=3 (ordinary bipartite).

A full E8 center is in the even unimodular lattice and the
norm bound is below 4, so it is a root. Its slice allows at
most 28 mutually compatible roots, in 28 incompatible
antipodal pairs. If k full E8 components occur, their squared
center norms contribute 2k. The other high rows have row sums
at most 17 in H, hence contribute at least (156-28k)/17 by
Cauchy–Schwarz. Already k=2 gives more than 48/5, so there
can be at most one. If that component has m rows then
2+(156-m)/17<=48/5 forces m>=27. Its internal degrees are
odd, so m is even and m=28.

Write c for this E8 center, T for the other 128 high vertices,
and s_T for their row sum. With delta=w-c-s_T/17 we have
||delta||²<=48/5-2-128/17=6/85, using
||s_T||²<=17*128 and (w,s_T)=128. If a low projection r
onto E8 is nonzero it is a root, since the E8 lattice is
integral and even and the norm budget is 3. Its residual
squared norm is one. If it has k neighbors in T its pairing
therefore satisfies |1-(c,r)-k/17|<=sqrt(6/85).
The value (c,r)=2 gives too many neighbors (r=c sees all 28),
and (c,r)=1 cannot occur either: from a full set of 28
pair indices choosing one root per pair, such an r pairs
to 2 or -1 with the selected root in its own pair.
A negative center pairing violates the displayed inequality
since k<=17. If the center pairing is zero, the inequality
forces k>=13. Every root orthogonal to c has magnitude-one
pairings on twelve of the 28 pair indices (check an integral
difference or a half-sign split 4+4 in all-half center
coordinates). For a compatible low projection these are all
positive, giving twelve neighbors in the E8 component as
well, above degree 17. Thus no low can attach to E8, a
contradiction.

Every high component now has H row sum at most 17.
An E7 center of norm 2 would need at least 27 high rows to
fit 2+(156-m)/17<=48/5, but its slice has 16 incompatible
pairs and so at most 16 usable rows. Norm 7/2 already failed
by its internal degree. For norm 3/2, the 27-root graph
has degree 16 everywhere and the budget forces m>=19.
Odd internal degrees require even m. Thus m is 20,22,24
or26. The exact Schläfli-slice enumeration checks these
sizes exhaustively, including coordinate generation from
the Cartan matrix, and none has all degrees 13 or 15.

Consequently the remaining rank-six spectrum would have
only ordinary bipartite line-graph high components, in
which every high row has three or five low neighbors.
This does not yet exclude the spectrum.
