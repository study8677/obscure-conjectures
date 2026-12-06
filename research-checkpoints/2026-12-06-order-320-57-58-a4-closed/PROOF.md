# Excluding the degree-57/58 least-root-four spectrum at order 320

The row has 108 highs of degree 58, 212 lows of degree 57, and positive roots \(4,52,60\) of multiplicities \(4,71,244\). The [star-only reduction](../2026-12-06-order-320-all-star-bases/PROOF.md) shows every high component has a star base. Their sizes are even, at least 12 by the mixed parity and budget, and at most 38 by the previously verified large-host bound (see the [high-host narrowing](https://github.com/study8677/obscure-conjectures/commit/8e3b0bf29339b64abf418d3ac7456188d6055253)).

Use the \(Q=60I-L\) frame of vertex vectors. Its center \(g\) has square \(C=320/60=16/3\) and has product one with every vertex. A star of size \(w\) has high Gram \(I+J\); the center projection in that star's span has square \(w/(w+1)\). The spans of different high components are orthogonal, so their center squares sum to at most \(C\). Since \(6\cdot12/13>C\), there are at most five stars; at least three are needed since \(2\cdot38<108\). The 337 sorted profiles consist of three to five even sizes in range summing to 108. All have positive residual center square \(C_*=C-\sum_iw_i/(w_i+1)\), since \(5\cdot38/39<C\).

For a low let \(r_i\) be its number of neighbors among the high vertices of star \(i\). Projection to the star span has square \(r_i-r_i^2/(w_i+1)\), and its product with the projected center is \(r_i/(w_i+1)\). Consequently the squared norm in the star spans plus the remaining center line is
\[
q=\sum_i\left(r_i-r_i^2/(w_i+1)\right)+
\left(1-\sum_i r_i/(w_i+1)\right)^2/C_*.
\]
Only masks with \(q\le3\) are allowed. A nonzero star mask contributes at least \(w_i/(w_i+1)\ge12/13\) to its local square (the local function is concave on \(1\le r_i\le w_i\)). There can therefore be at most three active stars on a low. For each fixed nonzero size tuple, the number of labeled masks is \(\prod_i\binom{w_i}{r_i}\). Repeated occurrences of one identical labeled mask have identical projection onto the star spans and residual center. If \(q>1\), its multiplicity is at most \(\lfloor 2/(q-1)\rfloor\): \(f\) identical projections cost \(f^2q\) in the square of the sum, whose full square is at most \(3f+f(f-1)\). Also a labeled mask with more than 44 high hits cannot repeat, since the common-neighbor count of a low pair is at most 44 (the adjacent Cauchy cap from the [least-root-four 57/58 reduction](../2026-12-06-order-320-57-58-a4-ordinary-only/PROOF.md)). Always cap exact repetitions by 212 as well. Thus each size tuple has an integer upper population capacity \(M_j\), computed by multiplying the per-mask cap by the labeled mask count.

For star \(i\), total incidences of lows with highs is exactly \(w_i(59-w_i)\). The adjacent high-pair codegree cap is 50 in this row, from the same reduction. The pair has \(w_i-2\) common highs, so ordered common-low incidence summed over the star is at most
\[
\sum_{\rm low}r_i(r_i-1)\le w_i(w_i-1)(52-w_i).
\]
The total number of nonzero masks across the graph is at most 212. These constraints give equalities \(Ax=b_0\), inequalities \(Gx\le c_0\), and bounds \(0\le x_j\le M_j\) on the size-group counts. For each profile the certificate assigns signed integer weights \(u\) to the incidence equalities and nonnegative integer weights \(v\) to the upper bounds. An actual population would obey
\((uA+vG)x\le u b_0+v c_0\), yet the left side is bounded below by \(\sum_j M_j\min(0,(uA+vG)_j)\). The checker derives every coefficient and verifies a strict gap in the opposite direction for all 337 profiles, using rational arithmetic only.

This contradiction excludes the entire degree-57/58 least-root-four spectrum at order 320. It does not exclude the other spectra or decide the full open graph question.
