# Fixed-dot filtering of low adjacency by anchored Gram matrices

We continue the degree-36/37 order-325 family with one non-star complete
bipartite base and cocktail components. The
[anchored checkpoint](../2026-12-07-order-325-anchored-residual-gram/PROOF.md)
leaves 24 possible mixed component profiles. It also certifies additional
required low types used here.

For two prospective distinct lows of types i,j, form a bag containing
their two vertices and one representative of every required type
different from i and j. A representative of a required endpoint type
can be taken to be the corresponding prospective vertex. If i=j, the
two occurrences represent distinct lows. For each admissible residual
dot x between the two vertices, test whether the enlarged Gram matrix
can be positive semidefinite with that pair's domain fixed to {x} and
all other pair domains unrestricted. Use the preceding exact rational
L D Lᵀ search. The fixed pair occurs only once in this bag, even for
i=j. If no positive semidefinite completion exists, x cannot occur
between any actual pair with the stated types.

For each low Gram bit separately, the projection enumeration now keeps
its exact overlap extrema for every residual dot. Discard the
impossible dots before aggregating extrema across a bit. If every dot
for one of the two bits disappears, remove that bit from the
adjacency model. These are necessary conditions even though the
retained pair and bit choices need not be jointly realizable.

Apply the earlier necessary linear rows with the updated possible and
forced neighbors and the new bit-conditioned overlap intervals.
Together with the previously proved type bounds, pair exclusions and
triple caps, the exact replay excludes these profiles:

- `0,18,20,20,20,23,23`
- `4,18,20,20,22,23`
- `4,20,20,20,21,22`

This leaves 21 profiles of this mixed family. It does not exclude the
entire degree-36/37 row or settle the conjecture.
