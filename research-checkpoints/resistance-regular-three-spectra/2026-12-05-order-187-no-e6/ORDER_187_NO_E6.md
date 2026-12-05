# Order 187: type E6 high components are impossible

We use the same positive semidefinite shift H=17I-L, its Gram rows h_v,
and w=(sum h_v)/17. The full frame has nonzero eigenvalues 17,15,6,
and ||w||²=11. Each high row has internal degree 10,12 or14. The
number of low neighbors of any vertex is odd for a high vertex
and even for a low vertex, by the diagonal L³ identity in the prior
reduction. Dot products between distinct full rows are 0 or 1.

Let C be a component whose generated root lattice is E6. Its center
c=proj_C(w) pairs to 1 with every chosen root, so lies in the dual
lattice. By the trace bound |C|<=27 and the mass bound
||c||²+(166-|C|)/16<=11, its squared norm is at most 37/16.
Move c to a dominant Weyl chamber. Its pairings with simple roots
are nonnegative integers at most 2 by Cauchy–Schwarz.
The independent exact Cartan calculation lists only norms 2 and
4/3 for nonzero centers in range. The norm-2 slice has only 20 roots
(and fewer mutually compatible ones), while the mass bound requires
at least 22 rows. For either remaining center the slice has 16 roots,
every row has ten dot-one neighbors within that full slice, and
the slice is connected (indeed, degree 10 on 16 vertices forces
connectivity). So any nonempty induced subgraph with minimum degree
10 is the full slice. Hence |C|=16 and it has 80 edges to the low class.

Each low projection r to the E6 span lies in the dual lattice and
has norm squared at most 3 and dot 0 or 1 with the 16 chosen roots.
The exact verifier checks all integer simple-root pairings in
[-2,2]^6. The valid nonzero projections are exactly ten vectors,
each having norm squared 4/3, center pairing 2/3, and eight neighbors
in C. Hence exactly ten low rows project nontrivially. Their
components perpendicular to c are five antipodal pairs of unit
vectors along five mutually orthogonal axes, as checked.

Write U for the five dimensions perpendicular to c inside the C span.
The high-component frame has eigenvalue 12 along c (its row sum)
and eigenvalue 4 on U, from the exact Gram spectrum. Other high
components are orthogonal to U. The ten low projections contribute
trace 10 on U. Consequently the full frame compression onto U
has trace 5*4+10=30. Its smallest possible eigenvalue on this span
is 6, so each vector of U is a full frame eigenvector of eigenvalue
6: the positive semidefinite operator `frame-6I` on the span has
zero quadratic form on U. This also fixes the low contribution on
U to 2I. The sum of all projections perpendicular to c is zero by
the choice of w. Along each orthogonal axis there must therefore be
exactly one positive and one negative copy. The frame's zero
coupling from U to the complement of the C span now forces the
residual vectors of each antipodal pair to be equal (apply the frame
to the corresponding unit axis and project outside the C span).

There are five pairs of low rows with identical residuals, and eleven
other low rows with zero projection to C. Within each pair the E6
dot is 1/3-1=-2/3 and the residual squared length is 5/3, so the two
are adjacent. Between two different pairs the E6 dot is always 1/3
and the residual vector is the same for both members of a given pair:
each member therefore connects to both or neither in the other
pair. Since low rows have an even number of low neighbors, each
paired row needs at least one neighbor among the eleven
zero-projection low rows. There are at least ten such edges.

On the other hand, each of the 150 high rows outside C gets an even
number of low neighbors from the five pairs, because its E6 projection
is zero and pair residuals agree. Its low-neighbor count must be odd,
so it needs at least one neighbor among those same eleven zero-projection
low rows. They have total degree 11*14=154 and already spend at
least ten incidences on paired lows, leaving at most 144. This cannot
cover 150 high rows. Thus type E6 is excluded.

For E7 the same center enumeration leaves either a norm-2 root with
32 slice roots in 16 incompatible antipodal pairs (too few for its
minimum 22), or the norm-3/2 center with 27 slice roots and degree 16.
Only the latter E7 case and the ordinary line-graph alternatives remain.
