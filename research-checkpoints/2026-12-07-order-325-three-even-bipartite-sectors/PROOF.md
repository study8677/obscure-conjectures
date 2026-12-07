# Three dense even bipartite component bounds

Consider ordinary connected bases with all site degrees even, in
the two order-325 rows. We treat (a,b,m)=(8,8,58), (4,8,26),
and (4,12,32), where m denotes the number of base edges.
These are scoped component trace bounds.

In the first two cases the missing edges form a simple bipartite
graph of six edges, all degrees even. A nonempty graph of this
kind decomposes into even cycles of length at least four.
The only six-edge possibility is a single hexagon.
In (4,12,32), each leaf has degree two or four by connectivity
and parity. There are eight degree-two and four degree-four leaves.
For the eight leaves that omit a pair of hubs, record how many
use each of the six possible hub pairs. The six counts sum to
eight, and the totals incident to each hub must be even.
These counts determine the base up to leaf permutation.
Enumerating them modulo the 24 hub permutations gives 17 profiles,
all replayed independently.

The checker uses the [spanning-tree projection enumeration](../2026-12-07-order-325-bipartite-sector-traces/PROOF.md)
and [residual deficit multiplicity bounds](../2026-12-07-order-325-dense-three-hub-traces/PROOF.md).
Write w and v for the hub coordinate sum and whole leaf zero-sum
squared projection. For selected leaf sites X, write u_X and v_X
for their coordinate sum and their own zero-sum squared projection.
Compare low squared norm with αw+βv+γu_X+δv_X with the following
coefficients:

| Profile | α | β | X | γ | δ |
|---|---:|---:|---|---:|---:|
| (8,8,58) | 13/8 | 0 | empty | 0 | 0 |
| (4,8,26) | 29/22 | 8/33 | three degree-two leaves on omitted hexagon | 5/33 | 5/22 |
| (4,12,32) | 49/38 | 21/38 | eight degree-two leaves | −9/152 | 3/19 |

The low coordinate sum on X is |X|aM/(a+b)−Σ_{i in X}dᵢ,
by subtraction of the high coordinate sum. Its sector trace is
at least 9(|X|−1) minus (1−1/|X|)Σ_{i in X}dᵢ, by high root
contributions and the frame minimum. Use the analogous whole side
bounds and the multiplicity-weighted deficits computed by Python.
The checker uses all low patterns passing bit, norm, outside charge,
and short-residual parity conditions and subtracts the full positive
deficit budget. Adding the high trace and applying the compressed
trace identity gives the following weakest bounds in each size:

| Profile | 32/33 | 36/37 |
|---|---:|---:|
| (8,8,58) | 687/140 | 2517/500 |
| (4,8,26) | 7858/3465 | 9926/4125 |
| (4,12,32) | 20813/7980 | 25601/9500 |

For example, 36/37 cannot pack two of the (4,8,26) components
together with a (4,12,32): the three lower bounds sum to more
than six, and their high-component spans are orthogonal. This
does not exclude the full row.
