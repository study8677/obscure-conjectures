# Order 192: the rank-four 27/30 spectrum is excluded

This is the candidate with degrees 27 and 30, positive roots
2,24,32 of multiplicities 4,32,155, eight low vertices and
184 high vertices. It does not address the different rank-three
27/30 candidate, which was excluded in an earlier checkpoint.

For a high vertex with l low neighbors the diagonal L³ identity
gives 632−3l equal to twice its triangle count, so l is even.
Use the Gram projector B=L²−56L+768I−4J. The low/high squared
lengths are 8 and 14. The neighbor deficit of a high row sums to
2*14=28; each low neighbor costs at least 14−10=4 by the integral
Cauchy–Schwarz bound and all other deficits are nonnegative.
Thus l is 0,2,4 or6.

## Every high component is an ordinary line graph

Use H=32I-L, with positive frame eigenvalues 32,30,8 and
Gram diagonal 5 on low rows and 2 on high rows. On the high
induced graph this is adjacency plus 2I, so the least-adjacency
-2 component classification applies. Cocktail attachments
cannot occur: a pair's difference unit direction has high
energy 2 and low energy at most 12*(1/2)²=3, less than
the minimum frame value 8.

The normalized Gram sum w has squared norm 192/32=6. Each
high component of m rows contributes a center norm of at
least m/32 by the row-sum Cauchy–Schwarz bound. Because spans
of different high components are orthogonal, the total
excess over these baselines is at most 6-184/32=1/4.
An exceptional component of rank r has m<=34r/4 from the
Gram trace-square bound (high diagonal 2, internal degree<=30).
So its center norm squared is at most 1/4+floor(34r/4)/32.
The exact dominant-center fixtures give only:
- E6: norm 4/3, requiring m>=35 by the excess bound, but its
  slice has 16 roots.
- E7: norms 3/2 and 2, requiring at least 40 and 56 rows,
  respectively, but their slices have 27 and 32 roots.
- Full E8: norm 2 by evenness/unimodularity (the bound is
  below 4), requiring m>=56, but a root slice selects
  at most 28 mutually compatible roots (opposite partners).
Thus every component is an ordinary line graph.

## No zero-low high vertex

At a high row corresponding to a base edge uv, a value l=0
requires d_u+d_v=32 and exactly 316 high-only triangles.
In a bipartite base no endpoint pair with that sum has
two-star triangle count 316.

For a nonbipartite base on at most 20 vertices, each endpoint
degree is at most 19, so the two-star count plus common base
neighbors is less than 316 for every pair summing to 32.
For a nonbipartite base on at least 21 vertices, any low
projection is integral: strictly half-integral coordinates
would already exceed its squared length 5. At a base vertex
of degree greater than 16 none of these low coordinates
can be negative, because all its neighbors would need
positive coordinates while its low projection is supported
on at most five vertices. The coordinate of the sum of all
rows is 16 throughout this base (edge sums 32, connected,
with an odd cycle), so such a degree greater than 16 is
impossible. Hence l=0 must use degrees 16,16, giving
at most 225 high-only triangles, again below 316.

Thus every high vertex needs at least two low neighbors,
for at least 368 cross edges. The eight degree-27 low
vertices can supply at most 216. Contradiction.
