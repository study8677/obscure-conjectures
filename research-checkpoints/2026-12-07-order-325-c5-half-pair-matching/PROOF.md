# A matching constraint on C5 half pairs in order 325

Work in the degree-36/37 row and the
[mixed batch of eight](../2026-12-07-order-325-mixed-common-moment-caps/PROOF.md).
A C5 half has squared norm 3/2, common dot 1/2 and odd high
neighbor count five. Any second nonzero projection costs
at least 7/8, so it can have just one partner. The partner
must give odd high count: it is either a half on another
C5 or a star projection. No C7 survives in the batch, a
C4/C6 half gives even count, and an integral cocktail
mark always gives even count.

## A half pair graph is a matching

Make a graph on the C5 components, putting an edge wherever
at least one low is half on both endpoints. Such a paired
low uses squared norm three in its two projections, so
has no residual outside them. Consider two lows associated
with edges sharing a component but having distinct other
endpoints. Their full dot is 3/2−d/2 from the shared C5,
where d counts private sign differences there. The dot
must be a bit, so d is odd, forcing opposite sign-word
parities on the shared component. There cannot be three
distinct other endpoints, since three parities cannot be
pairwise opposite. If a component has two partners,
any half there that targets a star must pair to a bit
with an exact pair low going to each partner. In these
two dot products it meets only the shared C5 and hence
would need opposite parity to both already opposite words.
So at a vertex with two partners all its halves are pairs.

For an edge, every low integral on all C5 components must
mark both endpoints or neither: its dot with an exact pair
on that edge otherwise equals 1/2. A C5 half low does not
mark any other C5, by the partner classification. Hence
integral marks are constant on connected groups of the
pair graph. A connected group of at least three cannot
receive any mark: four marks exceed squared norm three,
and exactly three use the whole norm with common dot
three rather than one. A component with two partners
would thus have no integral marks, forcing 58 half lows
by its owner charge 39−10=29.

However, for a fixed edge all its paired lows are represented
by ten private bits (five from either C5). Their full dot
for distinct words is 3−d/2, so distances are 4 or 6.
The normalized ten-coordinate sign vectors therefore have
pairwise inner product ±1/5. If there are n such vectors,
the Gram matrix has trace n, rank at most ten, and
squared Frobenius norm n+n(n−1)/25. Cauchy–Schwarz for
its eigenvalues gives n²/10≤n+n(n−1)/25, hence n≤16.
Two edges would supply at most 32 halves, not 58.
No vertex has two partners. The graph is a matching.

## Branch tests and exact witnesses

For a branch with k matching edges, the number of C5-pair
lows is at least k and at most 16k. If the unused common
budget R is less than one, a low cannot mark both ends
of any such edge: its projected norm is at least two
and its common pairing at least two, giving
1≤(1−s)²≤R(3−q)≤R. Here all other component common
pairings in this batch are nonnegative. Thus every matched
component has exactly 58 halves in that case, while each
unmatched component has at least 28. With c5 total C5
components their total half counter is at least
28c5+60k.

The checker adds these bounds to the common-direction
moments and the earlier C6 constraints, and tests all
possible k from zero to floor(c5/2). Eleven explicit
integer separating witnesses exclude their listed branches.
Two of the eight profiles have every branch excluded.
For four other profiles only k=0 remains. This leaves six
mixed profiles in the batch, with no assertion about
realization or the whole spectral row.
