# Exact certificates for star and cocktail-party high packings

We restrict the order-325 candidate rows to the case where
*each* high component is an ordinary star or a single-site
cocktail-party component. This is only a packing family,
not a complete spectral row. Use the
[ordinary odd hub bound](../2026-12-07-order-325-odd-hubs-cap13/PROOF.md),
[singleton petal classification](../2026-12-07-order-325-petal-singleton-base-only/PROOF.md)
and [star trace identity](../2026-12-07-order-325-ordinary-frontier-packings/PROOF.md).
An ordinary star can have b=7,9,11,13 high vertices (minimum degree,
parity, and hub cap). A cocktail-party component can have
k=4,5,6,7 petals, giving 2k highs. Their respective common
projection costs are b/(b+1) and one. Neither type has
more than fourteen highs per unit cost. In 32/33 the total
common cost is 65/7, so this entire family supplies at most
130 highs, insufficient for 154.

## Candidate multisets in the 36/37 row

Here M=39, there are 84 highs and 241 lows, and the total
middle trace is six. Enumerate multisets of the eight component
types having total order 84, cost c at most 325/39, and
sum of individual fractional trace lower bounds at most six.
Use the explicit star lower bounds from the earlier identity
and the cocktail-party lower bound 97/125.
There are 280 multisets satisfying these first tests.

For a low on a star of order b, its k high neighbors
determine its projected quantities as follows:
the projection norm squared is k−k²/(b+1), the common dot
is k/(b+1), and the zero-sum leaf-sector norm squared
is k−k²/b. This follows by projecting the marked leaf
indicator perpendicular to the alternating base vector.
For a cocktail-party component, the projection is zero,
the integral owner mark (norm squared one, common dot one,
2k high neighbors), or strictly half-integral (norm squared
(k+1)/4, common dot 1/2, k high neighbors). In the latter
case increment its half-integral counter by one.
All nonzero projections have squared norm at least 7/8.
A low therefore touches at most three components, by its norm
three. Enumerate those choices, quotient the permutations of
identical components, and discard any pattern with total norm
q>3, odd total high-neighbor count, or
(1−Σs_j)²>(325/39−c)(3−q). The last is Cauchy–Schwarz
on the remaining common-vector charge.

## Exact separation witnesses

For each type group j let n_j multiply its common cost c_j,
high order m_j, and rank r_j. Write s_j for the sum of
common dots of a low in that group. For stars let e_j
be the sum of their leaf-sector norms; for cocktails e_j
is the number of such components on which the low is half.
The full vector sum gives Σ_lows s_j=n_j(39c_j−m_j).
For star groups the frame minimum gives
Σ_lows e_j≥8n_j(b−1), subtracting the contribution b−1
of the highs in each star. For cocktails, the twin bound
gives Σ_lows e_j≥28n_j. Finally the total projected low
norm obeys

    Σ_lows q ≤ 9Σ_j n_j r_j + 25·6 + 30·39c/325 − 168,

by the compressed trace identity for the orthogonal sum
of high-component spans. Call this upper bound U.

A witness lists rational coefficients λ, a_j, b_j and d,
where b_j,d≥0. For every allowed individual low pattern
the checker verifies

    λ + Σ_j a_j s_j + Σ_j b_j e_j − d q ≤ 0.

But using the count of 241 lows, the exact common dots,
the side lower bounds E_j, and the total norm upper bound,
the sum of its left-hand side is at least

    241λ + Σ_j a_j n_j(39c_j−m_j) + Σ_j b_j E_j − d U.

The checker verifies that this number is positive for each
supplied witness. Thus every such multiset is impossible.
The [certificate file](certificate.json) gives 219 exact
witnesses. They include all twelve pure-star multisets that
passed the first tests. There are 61 multisets without
a witness in this file; one is pure cocktail and
[independently excluded](../2026-12-07-order-325-all-singleton-petal-packing-excluded/PROOF.md).
The other 60 are mixed star/cocktail cases unresolved by
this checkpoint. No claim is made about actual graphs for
any unresolved multiset.
