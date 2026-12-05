# The degree-56/58 rank-two spectrum at order 207 is impossible

The degree trace gives 28 low vertices of degree 56 and 179 high
vertices of degree 58. For the candidate roots 9, 46 and 60,
\[
 B=3(L-46I)(L-60I)-40J=5661E_9.
\]
The squared norms are eight on lows and 62 on highs. The exact
pair codegree formula is
\[
 c_{ij}=(B_{ij}+40)/3+(d_i+d_j-106)A_{ij}.
\]
Thus the frame products are integers congruent to 2 modulo 3,
with floors -58, -64, -70, and any product below -40 forces
adjacency.

As in the [Gram basis proof](../2026-12-05-order-198-rank-six-last-one-low/PROOF.md),
the total two-element basis determinant weight is \(5661^2\)
and the expected low count is \(28\cdot8/5661\). At least
\(5661(5661-224)\) of the determinant weight is all high.
Dividing by \(\binom{179}{2}\) and rounding up gives cutoff
1933. The generator checks maximum-determinant all-high
bases and their integral codewords. There are two retained
basis rows. The second has the explicit exact neighborhood
contradiction in the replay.

For the first row, the set of additional profiles must lie
within a maximal clique under the pair product integrality,
congruence and floor conditions. There are two such cliques.
For each one the exact centered frame, second moments and
two type totals are linear equations on the populations. The
checker assigns each possible population 0 through 179 of
the last high profile and eliminates rationally, verifying
there is just one nonnegative integral solution for each
clique. In both cases there is a high profile with 58
vertices, and another with at least two vertices whose product
with it is below -40. Every vertex of the latter profile
must join to all 58 vertices of the former. Its degree is
58, so this is its whole neighborhood. Two distinct vertices
of the latter profile are therefore nonadjacent and have
58 common neighbors. The profile has squared norm 62, so the
nonedge formula instead gives \((62+40)/3=34\) common
neighbors. This contradiction excludes the first basis and
finishes the spectrum.
