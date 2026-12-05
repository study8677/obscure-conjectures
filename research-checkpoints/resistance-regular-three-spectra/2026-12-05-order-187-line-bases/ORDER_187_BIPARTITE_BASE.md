# Order 187: large bipartite bases must have a leaf

Assume an ordinary line-graph high component is the line graph of a
connected bipartite base B=(U,V), with at least 17 base vertices
and minimum base degree at least 2. These assumptions lead to a
contradiction. Throughout, use H=17I-L and its Gram realization,
the high-component internal degrees 10,12,14, the odd count of
1,3,5 low neighbors at each high row, and the triangle count
(123-b)/2 for a high row with b low neighbors.

## Low incidences are unions of a few independent stars

Use e_i+e_j for the high row corresponding to base edge ij.
The span is the orthogonal complement of the alternating bipartition
vector. For a low row projected to this span, write x_i for
its coordinates, and define t_i=x_i on U and t_i=-x_i on V.
The edge differences t_i-t_j on U-to-V edges are 0 or 1.
Connectedness makes all t_i congruent modulo 1, and the sum of
t_i is zero by the span condition. Their squared variance is
the projection's squared norm, at most 3.

For n>=17, an integer sequence of length n and variance at most 3
has at most three entries differing from its most frequent value.
Indeed, if the largest multiplicity is at most n-4, the sum of
squared multiplicities is at most (n-4)^2+4^2 (concentrate under
the upper bound n-4). The pairwise-difference formula for variance
then gives at least 4(n-4)/n>3, since distinct integer values differ
by at least one. Subtract the common most frequent value from t_i
and return to signed coordinates y_i, preserving all edge sums.
At most three entries remain nonzero. Any negative entry needs all of its neighbors positive, so it can
only occur at a degree-2 vertex and uses all three exceptional
entries. The two positive coefficients must then be 1: each
of their vertices has degree at least 10, since the base degree
sum on every edge is at least 12, and has an incident edge to
an unselected vertex. The negative coefficient is therefore -1.
But the two positive stars give at least 10+10-2=18 neighbors
after excluding the edges to the negative vertex, beyond the
low degree 14. So there is no negative entry. An entry larger
than 1 also violates the 0-or-1 edge sums. Thus y is a
0/1 selection of at most three independent base vertices. Each
selected vertex contributes its entire star to the low adjacency.

Write d_i for the base degree and a_i for the number of low rows
selecting i. Along an edge ij the full row sum of H is
(d_i+a_i)+(d_j+a_j)=17. Hence d_i+a_i=A on U and B on V where
A+B=17; interchange the parts so A<=B.

## Frame and triangle restrictions

For a difference f=e_i-e_j of two U coordinates, the high
energy is d_i+d_j (their edge-stars do not overlap) and the
low energy is at most a_i+a_j because selection indicators
are 0/1. Other high components contribute zero. Thus the
full frame energy is at most 2A and at least 6||f||²=12,
so A>=6. Our degree assumption ensures both parts have enough
vertices for this test.

On an edge with endpoint degrees x,y, set a=A-x, b=B-y,
and l=a+b in {1,3,5}. High-only triangles number
binom(x-1,2)+binom(y-1,2), as a bipartite base has no triangle.
Triangles with one low neighbor contribute at least
a(x-1)+b(y-1), and at most this plus 2l: the low chooses at
most two additional centers, and each adds at most one edge
adjacent at the opposite endpoint. Triangles with two lows
contribute between zero and binom(l,2). The attached exact
table therefore tests the necessary interval containing (123-l)/2.

For A=7 or 8 all allowed edges have l=5 (endpoint sum 12).
Then this component's Gram row sum is 12. For component size m,
Cauchy–Schwarz on its row-sum vector yields a normalized center
norm-squared >=m/12. All other high components together have
row sums at most 16, and contribute >=(166-m)/16. Since
the normalized full-row sum has squared norm 11, m<=30.
Connected endpoint sums 12 force biregularity. If xy>=27,
the base order is m/x+m/y=12m/(xy)<=360/27<17. The only
remaining degree pair from the table is (2,10). Here m is a
multiple of 10 and the base order is 3m/5, so m<=30 and base
order >=17 force m=30. The center norm bound is then tight:
this component's center norm squared is m/12=5/2, and the
other 136 high rows contribute at least 136/16=17/2, which
exhausts 11. Their center therefore equals their row sum
divided by 16, by equality in Cauchy–Schwarz. In the (2,10)
component the table has A=7, so degree-2 vertices are each
selected five times and degree-10 vertices are never selected.
A low selecting s of the degree-2 vertices has center pairing
s/6, since this part has 15 vertices and the other part has
three (the normalized center coordinates are 1/6 and 5/6).
Its total row pairing is 1=s/6+k/16 with k<=14 outside high
neighbors. For s in {0,1,2,3} this requires s=3. Then the
21 low rows supply exactly 63 selections, instead of the
15*5=75 required. Hence A is not 7 or 8.

## The equality case A=6

Every U-coordinate difference attains the lower frame energy 6,
so is a full frame eigenvector of eigenvalue 6, and the low energy
bound is an equality. Consequently no low selects two U vertices.
In the V-coordinate of the frame equation for e_i-e_j, this forces
the number
[uy is a base edge] + [number of low rows selecting both u and y]
to be constant in u for each fixed y in V. At an actual edge
it is 1, because a low selects an independent set. Therefore
each nonedge pair (u,y) across the parts is co-selected by
exactly one low row. To justify the gauge explicitly, let K be the component frame
computed using the uncentered star indicators (and the high
rows e_i+e_j), and let P project off the alternating vector.
The true component compression is P K P. The U×U block of K
is exactly 6I, because no low selects two U vertices. For
f=e_i-e_j in U we have (P K P)f=6f. Thus Kf-6f is a multiple
of the alternating vector, but it is zero on U by that block
identity. The multiple is zero. This proves the claimed
cross-coordinate equation for the uncentered entries.

Put a0=|U|, b0=|V|. At a fixed y in V, the a0-d_y missing
pairs to U must be supplied by distinct low rows selecting y,
since no low selects two U vertices. There are B-d_y such rows.
So a0<=B=11. For a fixed u in U, a low selecting u cannot
also select two V vertices: the triangle table for A=6 shows
each V degree at least 6, so three disjoint stars would give
more than 14 neighbors except when their degrees are exactly
2,6,6. In that case all 14 neighbors of the low lie in these
stars. There are 1+15+15 internal star triangles at the low,
and at most six additional triangles from shared leaf vertices
between the two V-side stars. The U-side star shares no
endpoint with either V-side star because the centers are
independent. Thus it has at most 37 triangles, whereas a low
with no low neighbors has 38. This also excludes that case. Hence the b0-d_u missing
pairs at u require at least that many separate low rows,
whereas u is selected 6-d_u times. Thus b0<=6.
Since a0+b0>=17, both are equalities: a0=11, b0=6.
Every projecting low therefore selects exactly one vertex
in each part (the missing pair counts saturate the selection
capacities on both sides).

In consequence a low neighbor of edge ij contributes exactly
d_i-1 or d_j-1 mixed triangles, according to its selected
endpoint. There cannot be extra same-label edges at the
other endpoint because the low selects only one vertex in
each part. The exact table with the extra allowance reduced
to zero leaves only endpoint sums 12. Connectedness forces one degree
pair throughout the component, but 11x != 6y in every row
of the exact table.

Thus any connected bipartite base of an ordinary high component
with at least 17 base vertices has a leaf.
Smaller bipartite bases and nonbipartite bases are not excluded
by this argument; the order-187 spectrum remains open.
