# Order 160: all multiplicities of the (4,12,20), degree 17/18 family

Use B=256 E_4=2L²−64L+480I−3J. It is an integral Gram
matrix, all entries odd, low squared norm 1, high squared
norm 9. The low class is nonempty in each spectral candidate.
Any two low vectors have an odd integral dot in [-1,1],
hence they are collinear, of the form ±u for one unit vector u.

The projection of a high vector on u is an odd integer of
absolute value 1 or 3. Its absolute value is 3 precisely
when the whole vector is ±3u, by equality in Cauchy–Schwarz.
The frame bound along u gives
  256 = 160 + 8*(number of high vectors of the form ±3u),
so there are exactly 12 high axial vertices in total.

Fix one of the axial high vertices. Its degree is 18 and its
neighbor-dot sum must be (18−4)·9=126. An identical neighbor
contributes 9. All other vectors (opposite axial, nonaxial,
or low class) contribute at most 3. Therefore at least 12
neighbors share its identical vector. Including the vertex
itself would require at least 13 axial high vertices, but
there are only 12. Contradiction, independent of rank.
