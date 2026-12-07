# A trace bound for petal components with many petals

Consider a component with petals in either order-325 spectrum.
Use the [signed incidence model and rank-nine cap](../2026-12-07-order-325-petal-rank-nine-cap/PROOF.md)
and the [compressed frame identity](../2026-12-07-order-325-balanced-trace-budget/PROOF.md).
Let a be the size of the owner side of its connected bipartite
base, b the opposite side size and k the number of private petal
axes, so the rank is r=a+b+k. We consider r≥5. The singleton
base case can be included with a=1,b=0. Let m₀ be the number
of base edges, so m=m₀+2k is the number of highs in the component.

The common projection p has coordinate one on the owner side
and zero elsewhere, because the two roots of each petal
pair to one, and this value propagates along the base.
Let h count the half-integral lows in the component; there
are at least 28 by the petal-pair spectral argument. Each of
their r coordinates is ±1/2, since an absolute value at least
3/2 would make its squared norm at least r/4+2>3. An
integral low has zero private coordinates because its two
bits at any petal differ by twice that private coordinate.

For a projected low, write s for its inner product with p,
the sum of its owner-side coordinates. The graph vector sum
gives Σ_lows s=Ma−m, since each high pairs to one with p.
On the owner side an integral projection has squared norm
at least s, by x²≥x for integer x. A half projection has
owner-side squared norm a/4 and s≤a/2, so it has squared
norm at least s−a/4 on that side. Thus the owner-side low
trace is at least Ma−m−ah/4. The opposite-side sector has
frame trace at least 9b; each ordinary base root contributes
one and petals contribute zero. Lows therefore contribute
at least 9b−m₀ there. The private axes receive kh/4 from
the lows. Adding the high trace 2m to these three low
contributions gives the compressed trace bound

    Ma + 2k + 9b + (k−a)h/4.

If k≥a, insert h≥28. The result simplifies to 9r+(M−16)a.
Because ||p||²=a, the compressed frame trace identity is
9r+(M−14)t+(M−9)aM/325. Hence the fractional middle trace
satisfies t≥(27/35)a and t≥(97/125)a respectively in the
32/33 and 36/37 rows. The bound is per component, not an
exclusion of either full candidate spectrum.
