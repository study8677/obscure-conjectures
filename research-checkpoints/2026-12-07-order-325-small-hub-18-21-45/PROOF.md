# The 18+21+45 ordinary bipartite packing in degree 36/37

Use the [sector and multiplicity method](../2026-12-07-order-325-two-more-ordinary-packings/PROOF.md).
The ordinary components considered here are line graphs of
connected simple bipartite bases, with the smaller side called
the hubs. Every edge uv of a base has deg(u)+deg(v)-2≥6
because the induced high graph has minimum degree six.

* Even 3-by-9 with 18 edges: each leaf has degree two. Each hub
  is incident to an edge, so has degree at least six. The sum
  is 18, hence each hub misses exactly three leaves. This
  determines the base up to isomorphism.
* Odd 3-by-13 with 21 edges: four leaves are adjacent to all
  three hubs and nine leaves have degree one. A hub incident
  to no degree-one leaf would have even degree four. Thus
  each hub has a degree-one neighbor, requires degree at
  least seven, and the sum 21 forces all three degrees to
  be seven. Each hub has exactly three private leaves.
* Odd 5-by-11 with 45 edges: leaves have degree 1, 3 or 5.
  If there are k degree-one leaves, there are 5−2k degree-three
  leaves, since exactly ten edges are missing. Enumerate
  k=0,1,2, then enumerate multisets of omitted hub quadruples
  and pairs under the five-hub permutations. Each hub has an
  even omission count. After requiring connectivity and the
  minimum line degree, seven profiles remain.

The checker derives exact trace lower bounds with the same
outside-charge and short-residual parity filters, coordinate
sums, zero-sum sector bounds and positive-deficit
multiplicity caps as in the linked method. Its inputs below
are weights on y rather than the scaled coordinate
`(a+b)*y` used inside the implementation. For all three
the whole leaf side is a sector. For the odd 3-by-13 base
the nine degree-one leaves form an additional sector.

| Base | Coordinate weights | Leaf-side sector | Additional sector |
|---|---|---:|---:|
| Even 3-by-9, 18 | 11/9 on hubs | 5/8 | 0 |
| Odd 3-by-13, 21 | 357/304 on hubs, −9/304 on degree-one leaves | 455/608 | 27/608 |
| Odd 5-by-11, 45 | 15/11 on either side (verify both bounds, take the greater) | 79/144 | 0 |

Enumerate spanning-tree bit projections from two roots, then
take the weakest of the profile bounds for each base.
The exact low traces are bounded below by 463/4, 46725/304,
and 25675/176. After adding high trace and subtracting the
minimum-frame and common-direction contributions, these
give bounds 893/500, 78927/38000, and 15577/4400 on the
respective fractional middle traces. Their sum equals
38682/5225 > 6, the entire trace budget. Orthogonality of
distinct high-component spans rules out this packing only.
