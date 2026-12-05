# Order 187: no bipartite line-graph base of order at least 17

The preceding leaf restriction excludes every such base with
minimum degree at least two. Here we exclude the remaining
large connected bases that contain leaves. We use the same
Gram shift, ordinary line-graph realization, and parity and
triangle identities as in the preceding checkpoint.

The integer-potential variance proof does not need the minimum
degree assumption: every low row can still be represented by
at most three nonzero base coordinates y, and the sum of its
coordinates on a base edge is 0 or 1. A negative coordinate at
degree two is impossible by the same 18-neighbor argument;
a negative at degree at least three requires more than three
nonzero coordinates. Thus negatives can only occur at leaves.

For any leaf u with neighbor v, the endpoint degree sum 12,14
or 16 gives d_v=11,13 or15. The latter two yield at least 66
high-only triangles at the high row uv, above its total.
Thus d_v=11, and the high row uv has five low neighbors.
For a low row with nonzero coordinate at v, positivity at v
is necessary (its degree is 11), and that coordinate is 1
because at least one neighbor has zero coordinate. At most
two other nonzero coordinates can cancel edges of its star.
Hence that low row is adjacent to at least nine of the eleven
high edges incident to v. If two low rows had coordinate 1
at v, some such high edge would be adjacent to both, and each
would create at least eight mixed triangles at that edge.
The other base degree on any edge at v is 1, 3 or 5; the
high-only triangle count is respectively 45, 46 or 51,
whereas the total is 59, 60 or 61. The maximum gap is 14,
less than the at least 16 mixed triangles. Thus at most
one low row has coordinate 1 at v.

Because v is never negative, the coordinate of a low row at u
can only be -1, 0 or 1. A negative requires the unique low
centered at v, and changes their edge pairing from 1 to 0.
The sum of these coordinates at u is therefore precisely
5 minus the number (zero or one) of low rows centered at v:
this follows simply by summing y_u+y_v over all low rows.
Thus d_u+sum_low y_u is either 5 or 6. In the connected base
the row-sum condition makes d_i+sum_low y_i constant on each
part, with its two constants summing to 17. In particular
all leaves lie in one part U, whose constant A is 5 or 6.

## Leaf-side constant 5

There cannot be two nonleaves in U: low coordinates at both
are 0 or 1, since negatives occur only at leaves and a positive
higher than 1 would require every neighbor negative, exceeding
the support bound at degree at least three. At degree two it
would require both neighbors negative leaves, which together
with the coordinate isolates a three-vertex base, contrary
to connectedness and size at least 17. The frame-energy test
on their coordinate difference gives at most 2A=10 below 12.

If all vertices of U are leaves, the only connected possibility
is the degree-11 star on 12 vertices. Otherwise there is exactly
one nonleaf in U, adjacent to every vertex in V by connectedness.
Every vertex in V must have a leaf neighbor (otherwise it too
is a leaf, forbidden in this part), so all have degree 11.
Writing b=|V|, the nonleaf in U has degree b, and the edge
degree sums and its nonnegative low coordinates give b=3 or 5.
The base has 10b+1 vertices in U, b in V, and 11b edges.
Its normalized center squared norm is b(10b+1)/(11b+1),
from the constant center coordinates in a connected bipartite
base. The other high components contribute at least
(166-11b)/16. Both possible sums are greater than 11,
contradicting the full normalized row-sum norm.

## Leaf-side constant 6

No neighbor of a leaf is selected by a low row, by the formula
for the constant at a leaf. Hence no negative coordinate occurs
anywhere. All low restrictions are 0/1 independent star selections.
The equality case for U-coordinate differences in the preceding
checkpoint now applies, even though leaves are allowed. The
uncentered U×U frame is 6I and its cross entries to any fixed
vertex of V are 1, as established by an actual base edge and
the gauge argument there. Thus each missing U,V pair must be
co-selected by exactly one low row. At a V vertex this implies
|U|<=11 because no low selects two U vertices.

Every V vertex has degree at least 6, since U degrees are at
most 6 and every edge has degree sum at least 12. As the base
contains a leaf, all base degrees have odd parity along the
connected base (every edge has even endpoint sum), so V degrees
are at least 7. A low selecting any U vertex cannot select two
V vertices, since those independent stars would have at least
1+7+7=15 neighbors. The missing-pair count at each U vertex
therefore gives |V|<=6. Because the base has at least 17 vertices,
its parts must have sizes 11 and 6, and every projecting low
selects exactly one vertex of each part by equality of the
missing-pair counts. Hence there are no extra mixed triangles
in the local degree table, as in the previous checkpoint.
The table with endpoint degree at least one leaves only
(2,10),(3,9),(4,8),(5,7), none admitting a leaf. Contradiction.

This excludes all bipartite bases of order at least 17 for
ordinary high components in the order-187 residual spectrum.
Bipartite bases of order at most 16 and the previously bounded
nonbipartite bases still need to be checked; the spectrum is not
fully excluded.
