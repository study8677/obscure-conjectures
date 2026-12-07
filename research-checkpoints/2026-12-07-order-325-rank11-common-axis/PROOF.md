# The rank-11 common residual axis excludes this component in both order-325 rows

Use the [ordinary nonbipartite coordinate setup](../2026-12-07-order-325-nonbipartite-rank-caps/PROOF.md) and the [parity restriction](../2026-12-07-order-325-parity-and-degree-caps/PROOF.md). The full Gram frame (F) on the vertex span has eigenvalues (9,S,M), with ((S,M)=(30,35)) or ((34,39)). The vector (P), with inner product one with every vertex, spans the (M)-eigenspace, has squared norm (C=325/M), and is the vertex sum divided by (M). Low vertices have squared norm three. A rank-11 ordinary nonbipartite component is in site coordinates with highs (e_i+e_j) and (P) projected to the all-halves vector. Its connected base has all degrees even: uniform parity follows from high-neighbor parity, and 11 odd degrees would violate the degree sum. In particular no site is a leaf. There exists a low having strictly half-integral projection, by the odd-(M) site-sum argument in the coordinate setup.

## Extend by a single axis

A strictly half-integral low projection has each coordinate of magnitude (1/2), since one coordinate of magnitude at least (3/2) would make the squared norm exceed three. Its residual therefore has squared norm (1/4). For any two such projections their inner product is an odd multiple of (1/4), whereas their full dot is a bit. A residual inner product can have magnitude at most (1/4); equality in absolute value is therefore necessary. All the half-integral residuals lie on a common line. Adjoin a unit coordinate axis (u) along this line. Each strictly half-integral low now lies wholly in the extended 12-dimensional space, with all coordinates of absolute value (1/2). Highs in other components have zero (u)-coordinate: their dot with the original residual has absolute value at most (\sqrt{2}/2<1), and it must be an adjacency bit since they are orthogonal to the 11-site span. Highs in the component also have no (u)-coordinate.

An original integral projection has at most two nonzero coordinates, each in ({-1,1}); three would use its full norm and pair to an odd half-integer with (P). Pair this low with any fixed half low having residual (u/2), reversing the orientation temporarily if needed. If its integral projection has zero or two marks, the projected dot is integral and the residual dot has magnitude strictly below one, forcing zero axis coordinate. If it has one mark, the projected dot is a half-integer and the residual dot has magnitude at most (\sqrt{2}/2), so the axis coordinate is (+1) or (-1). Thus all extended integral low projections are zero or have exactly two signed unit marks. Each norm-two projection is unique among lows by the [duplicate projection argument](../2026-12-07-order-325-rank12-cap40/PROOF.md), which applies to the extended span because all half lows now have no residual, and all highs outside the component are orthogonal to the entire extended span.

## Fix the orientation of \(u\)

Orient \(u\) so that \(s=\langle P,u\rangle\ge0\). The pairing of any full half vector with \(P\) shows that \(s\) is a half-integer with odd numerator, so this orientation is well-defined. The squared norm of the component of \(P\) outside the initial site span is \(C-11/4<(7/2)^2\), leaving \(s=1/2,3/2,5/2\). Write \(H\) for the number of half lows. We have \(H\le79\): for each such vector \(v\), the polynomial \(p_v(x)=\langle v,x\rangle(\langle v,x\rangle-1)\) vanishes on all other half lows and equals six at \(v\), so their restrictions to the half sign cube are linearly independent. Squares \(x_i^2\) are constant on that cube, and the restrictions lie in the span of one constant, 12 linear monomials and 66 products of distinct coordinates. This bounds the dimension by 79.

Let \(N_+,N_-\) count integral lows with axis coordinates \(+1,-1\), respectively. Writing \(F_{uu}=\langle u,Fu\rangle\), the frame gives
$$
Ms=\sum_v\langle v,u\rangle \le N_++N_-+H/2
=F_{uu}+H/4
\le S+(M-S)s^2/C+79/4.
$$
The last bound uses the squared length (s^2/C) of the projection of the unit vector (u) onto the (M)-eigenline. For (s=3/2) and (s=5/2), the final upper bound is strictly below (Ms) in both rows, as replayed. Thus (s=1/2), and all half lows have four negative coordinates among the 12.

If there were a half low with positive axis coordinate, its four negative sites would all be ordinary, none a leaf. The [half-neighbor matching argument](../2026-12-07-order-325-rank12-half-neighbor-matching/PROOF.md) applies with the axis as an isolated twelfth site: the negative sites have positive base degree and none are leaves, both kinds of integral and half projections have the required forms, and each norm-two projection is unique. Its degree would thus be at most (28+3=31). This is too small in either row. Consequently all half lows have negative axis coordinate.

## Count negatively marked axis neighbors

Fix any half low (w), with (e) high neighbors. Its three negative ordinary sites are independent, and the fourth negative site is the axis. Its eight positive sites are ordinary. An adjacent half low must share exactly two negative sites with (w), one of which is the axis. Thus for each pair of new negative sites among the eight positives, at most one half neighbor can use that pair, otherwise their negative sets would share three sites. The pair must be a missing base edge and forbids an integral low with two positive marks there (their dot would be (-1)). There are at most (28-e) such slots including the integral alternatives. The only other integral neighbors have a negative axis mark and a matching positive ordinary mark, because an ordinary negative mark would require all its base neighbors to be marked positively, and the ordinary base has minimum degree two. Thus (w) has degree at most (28+N_-).

All axis sign halves being negative, we have (M/2=N_+-N_--H/2). Together with the squared-coordinate identity this implies
$$
M/2+2N_-+3H/4=F_{uu}\le S+(M-S)/(4C).
$$
Since \(H\ge1\), it gives \(N_-\le6\) in 36/37 and \(N_-\le5\) in 32/33. In 36/37 alone this would already contradict the low degree 36.

## Opposite axis classes cannot supply the required marks

Every integral low with axis mark \(+1\) or \(-1\) must have its other mark positive, at an ordinary site. Otherwise that ordinary site would be negatively marked and all of its base neighbors would be unmarked, producing a forbidden dot \(-1\) with a high. All lows in these two classes have unit residuals off the extended span. For a negative-axis low its projected dot with \(P\) is \(1/2-1/2=0\), so its residual pairs to one with the residual of \(P\).

Two negative-axis lows have distinct ordinary marks by projection uniqueness. They share projected dot one, so the inner product of their unit residuals is zero or minus one. Minus one is impossible, since the residuals would be opposite but both pair to one with the same vector. Thus the residuals of the negative-axis lows are mutually orthogonal.

Every positive-axis low has projected dot minus one with each negative-axis low whose ordinary mark differs from its own. Therefore its unit residual must be equal to the residual of each such negative-axis low; equality in Cauchy–Schwarz is forced by the adjacency bit. But \(w\)'s degree bound \(28+N_-\) requires \(N_-\ge4\) in either row. Distinct ordinary marks imply at least two negative-axis lows have marks different from the given positive-axis low. Their mutually orthogonal unit residuals cannot both equal its residual. Thus \(N_+=0\), contradicting \(M/2=N_+-N_--H/2>0\).

So neither row permits an ordinary nonbipartite rank-11 component. This does not exclude either spectral row in full.
