# A low-edge count excludes the final mixed star/cocktail-party packing

The [prior exact pairwise reduction](../2026-12-07-order-325-mixed-low-pair-compatibility/PROOF.md)
leaves one mixed packing for the order-325 degree-36/37 row:
four S13 stars, two C5 cocktail components, and one C6 cocktail
component, with no C5 half-pair edges. We use the same exact
finite types, moments and pairwise dot tests, and strengthen
the low-degree constraint for one type.

Call a low of type A one whose only nonzero component
projection marks ten highs on a single S13 star. The exact dot
test in the checker shows that an A can be adjacent to only
three low types: A itself, B (marks two highs on one star and
zero elsewhere), and C (marks all thirteen highs on one star
and one high on a different star, zero elsewhere).
The type indices in the deterministic replay are 18, 3 and 7.

## Same-star A vertices form a triple packing

A type A vector has projected norm squared 20/7; thus its
residual squared norm is 1/7. Two type A vertices on different
stars cannot be adjacent because their component dot is zero
and their residual dot has magnitude at most 1/7.

In a fixed star let T,T' be the complementary triples of
unmarked high sites. Put r=|T∩T'|. The ten-mark sets intersect
in 7+r sites, and their projected star dot is
7+r−100/14=r−1/7. After adding the residual, the full dot is in
[r−2/7,r]. To be a bit it must equal r, and r≤1. In particular
the omitted triples are distinct and no pair of sites occurs
in two triples. Each triple uses three of the 78 site pairs,
so each star has at most 26 type A vertices and the four stars
have at most 104 in total.

Each site belongs to at most six of these triples, because
their other two sites are pairwise distinct among the other
twelve. A type A vertex is adjacent to another A on its star
only when their triples intersect in one site, so it has at
most 3·(6−1)=15 such neighbors.

## Low-degree flow bound

A type A vertex has ten high neighbors and total degree 36.
It must therefore have at least 26−15=11 neighbors of types
B or C. Each such neighbor can be adjacent to type A vertices
on at most one star. For a type B vertex, the residual dot
against A has magnitude at most sqrt((1/7)(9/7))=3/7, so an
edge requires its marked star to be the same. For a type C
vertex, the magnitude is at most sqrt((1/7)(8/7))<3/7.
If its single-mark star overlaps A, the projected dot is at
most 1−10/14=2/7, still too small; if neither star overlaps
the dot is zero. Thus only its full-mark star may contain
A neighbors. On any single star there are at most 26 of them.

Writing n_A,n_B,n_C for the three frequencies, the resulting
exact upper bounds are

    n_A ≤ 104,       11 n_A ≤ 26(n_B+n_C).

## Exact replay

Append the two bounds to the preceding rational low-type
system, retaining the at-most-one cap for every self-incompatible
type. The verification recomputes the possible adjacent types
of A and the self conflicts, then checks the sparse separating
witness on every low type and the necessary vector of totals.
Its value is nonpositive on all types but strictly positive
on the graph-wide totals. So the final branch is impossible.

Together with the prior profile certificates, no mixed packing
in this batch is compatible with the degree-36/37 row. Other
high-component families and the full candidate row are not
excluded by this result.
