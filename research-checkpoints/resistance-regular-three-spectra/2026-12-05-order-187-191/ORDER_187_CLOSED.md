# Order 187 is excluded

This closes the final order-187 spectrum in the three-positive-Laplacian-
eigenvalue resistance-regular graph search. It proves a finite-order
result only; it does not solve the unrestricted existence problem.

The remaining candidate at this order has 166 vertices of degree 15
and 21 of degree 14, and positive Laplacian eigenvalues 2, 11, 17
with multiplicities 8, 43, 135. We call the first class high.
Use the shift H=17I-L with Gram rows h_v. Its eigenvalues on the
row span are 17, 15 and 6. Write w=(sum_v h_v)/17; then
(w,h_v)=1 for all v and ||w||²=11. Every high vertex has
1, 3 or 5 low neighbors, so its internal high degree is 14,12 or10.
The diagonal third-moment identity gives its triangle count
(123-b)/2 if it has b low neighbors.

The preceding checkpoints establish the following reductions:
* The connected high components are ordinary line graphs or
  exceptional root components. All cocktail attachments, E6 and
  full E8 components have been excluded.
* An E7 component can only be the 18-vertex representative
  remaining in the E7 replay, with normalized center norm squared
  3/2. This applies to every E7 component, irrespective of what
  the other components are.
* A connected bipartite base of an ordinary high component has at
  most 16 vertices. A connected nonbipartite base of an ordinary
  high component has at most 12: in its ordinary line-graph
  coordinates, any projected low row has all integer or all
  strictly half-integer entries. Connectedness propagates this
  dichotomy from the integer edge sums; an odd cycle ensures
  twice each entry is integer. At base order at least 13 the
  half-integer case exceeds the low squared norm 3. Yet the
  normalized center is c=(1/2,...,1/2), so the sum of the low
  projections has coordinates 17/2-d_i, not integers.

## The additive budget

Spans of different high components are mutually orthogonal. For
a high component of size m, let s be the sum of its high Gram rows.
Each internal high row sums at most 16, so ||s||²<=16m and
(w,s)=m imply that the projection of w onto this component has
squared norm at least m/16. Subtract that baseline and call the
excess cost. All costs are nonnegative and their sum is at most
11-166/16=5/8. The costs are explicit for the remaining types:
* bipartite ordinary base with part sizes a,b and m edges:
  ab/(a+b)-m/16. The component center is constant on either
  part, takes values b/(a+b) and a/(a+b), and is orthogonal to
  the alternating vector.
* nonbipartite ordinary base of order n and m edges:
  n/4-m/16, since its center has coordinate 1/2 everywhere.
* E7: 3/2-18/16=3/8, so at most one.

Ordinary components cannot have cost zero. Equality in the earlier
Cauchy–Schwarz bound forces every internal row to sum to 16. Thus
all base edge degree sums are 16: the base is biregular if
bipartite, and regular of degree 8 otherwise.
* A bipartite base with at most 16 vertices must then have
  exactly 16 and be complete bipartite, as the two endpoint
  degrees sum to the base order and cannot exceed the opposite
  part sizes. The one-low-neighbor triangle count 61 requires the
  endpoint degrees to be 4 and 12 or 5 and 11: the high-only
  count must lie between 48 and 61 (at most thirteen more
  mixed triangles), and equals the two endpoint star counts.
  For a low projection to either base, use the integer-potential
  variance argument of the preceding bipartite proof. At length
  16 a sequence of variance at most 3 has at most four entries
  off its mode (five would give variance at least 55/16).
  Negative coefficients cannot occur, since every vertex has
  degree at least four, and one negative would require more
  than four exceptional entries. Thus low incidences come
  from at most four independent selected star centers.
  At degrees 4 and 12, the one low must contribute exactly
  three mixed triangles, so only degree-4 vertices can be
  selected. Each of them is selected once, since every high
  row has a unique low neighbor. A difference between two
  degree-4 coordinates then has high energy 8 and low energy
  at most 2, below the frame minimum 12. At degrees 5 and 11,
  ten mixed triangles are needed; a degree-5 star could
  contribute at most 4+3=7, even with all three extra centers.
  Hence no degree-5 vertex is selected, and a difference of
  two such coordinates has energy 10, again below 12.
* In a nonbipartite degree-8 base, n<=12 and at least one low
  projection is half-integral (otherwise the low projection
  sum could not have its required half-integer coordinates).
  Any half-integral projection in this order range has entries
  ±1/2: one entry of magnitude 3/2 would add 2 to the squared
  norm n/4, exceeding 3. Its negative vertices form an independent
  set of size k<=n-8, and it is adjacent to m-8k>=64-4n>=16
  high rows in this component, exceeding its total degree 14.

## Exact terminal census

The verifier deliberately overapproximates connected bases by
their degree histograms; no graph-realization assumption is needed.
Base degrees have the same parity throughout a component since
their sum on each edge is 12, 14 or 16. For each possible edge
endpoint degree pair it uses the high-only triangle bounds,
the high row total, and the fact that mixed triangles use at
most thirteen further neighbors for each low neighbor. In the
nonbipartite case a base triangle on the edge adds one high
triangle, with common-neighbor count between max(0,x+y-n) and
min(x-1,y-1). It also applies the following necessary condition
to each nonbipartite histogram: a half-integral low projection
exists, its negative vertices are independent, and its high
neighbors number m minus the degree sum on that independent
set. For k negative vertices, each selected degree is at most
n-k; the sum of the k largest eligible degrees is therefore an
upper bound. The projection entries really must be ±1/2 here
too, because n>=7 (some edge has degree sum at least 12).
When n=12 that projection has norm exactly 3, so its full
Gram row has no residual outside the component. Then its
pairing with w is (12-2k)/4=1, forcing k=4.

This produces 60 possible (edge count, excess cost) descriptors
for ordinary components. Repetitions are allowed, even if those
descriptors cannot be realized by graphs. The exact rational
reachability computation finds no combination reaching 166
at cost at most 5/8 without E7, and none reaching 148 at cost
at most 1/4 after including an E7 component. Thus the
remaining order-187 spectrum is impossible.
