# Degree-38/39 obstruction by moment-separated groups

The order-210 spectrum under consideration has positive
roots 1,35,42 with multiplicities 3,69,137. There are 192
high vertices of degree 39 and 18 low vertices of degree 38.
Let (B=(L-35I)(L-42I)-7J=1394E_1). Its diagonal is
20 on a high and 19 on a low. Write v_i for its Gram
vectors. Products are integers, each row sums to zero and
the sum of the squared entries of row i is (1394 B_{ii}).

The eigenvalue identity (LB=B) gives total deficit
(B_{ii}) over the neighbors of i, with edge cost
(B_{ii}-v_icdot v_j). All costs are nonnegative:
Cauchy–Schwarz and integrality give product at most 20
on a high row and at most 19 on a low row. A product
below zero would cost more than the whole deficit,
so every graph edge has nonnegative product. A graph
nonedge has product equal to its common-neighbor count
minus seven. Hence every product is at least −7.

At every high, at most twenty neighbors can have positive
deficit, because deficits are integers. Thus at least
nineteen neighbors have product 20, which requires the
same high Gram vector by equality in Cauchy–Schwarz.
Every distinct high profile (vector occurring at a high)
therefore appears at least twenty times.

For a row with diagonal N, take (f_N(x)=(x+7)(N-x)).
It is nonnegative on the full product range. The first and
second moments give (sum_j f_N(B_{ij})=210cdot7N-1394N),
which is 1520 for a high and 1444 for a low. Against any
fixed high profile the product x appears at least twenty
times, so (20f_N(x)) is at most that row's total. By
integer enumeration, products between distinct high profiles
are in ([-7,-4]cup[17,19]), and products from a low
to a high profile are in ([-7,-4]cup[16,19]).

Say two high profiles are near if their product is at least
17, including each profile with itself. The relation is
transitive: if two consecutive pairs are near, each squared
distance is at most 6, so the two outer profiles have squared
distance at most 24 and product at least 8. The gap in
the allowed range then makes them near. Thus the high
profiles fall into disjoint groups, with negative product
between groups, so no high-to-high edge joins groups.
There are at least two groups: otherwise the sum of a high
row would be at least (192cdot17-18cdot7>0), false.

Each low has at least one high neighbor. Indeed the cubic
diagonal identity at a low gives (2T-h=931), where h is
its number of high neighbors, so h is odd. A low has product
at least 16 to every high profile to which it is adjacent,
because an edge has nonnegative product. It cannot have
product at least 16 to high profiles in two groups: each
squared distance from the low would be at most 7, so the
two high profiles would have squared distance at most 28
and product at least 6, which is in the near range by the
gap. Assign each low to its unique group. All its mixed
edges stay in that group.

For lows u and v in different groups choose a high profile
w of a high neighbor of u. Then (ucdot wge16) while
(vcdot wle-4). Orthogonally project both lows along w.
Their product along w is at most (-16/5), and their
perpendicular squared norms are at most (31/5) and
(91/5). Thus their total product is at most
(-16/5+sqrt{2821}/5<8), hence at most 7 by integrality.
A low-to-low edge between groups costs at least 12 of a low's
total deficit 19. Therefore every low has at most one
neighbor outside its group. All intergroup edges are part
of a matching on low vertices.

Take any group together with its assigned lows. Its size s
and its complement both have at least twenty vertices,
because there are at least two high groups and each contains
a full high profile. There are at most eighteen cut edges.
The Laplacian Rayleigh quotient on the cut vector gives
[
lambda_2le rac{210,|partial S|}{s(210-s)}
le rac{210cdot18}{20cdot190}<1.
]
This contradicts the candidate's smallest positive eigenvalue
one for the connected graph.
