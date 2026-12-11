# The thirteenth diagonal

For fixed integer $k\ge3$, let $n=k+13$ and $M=n+k$. Write
$E_s(X)=\sum_{i\ne j}\exp(s\langle x_i,x_j\rangle)$ for $M$ unit vectors in $\mathbb R^n$. We prove that its infimum tends to $4k(k-1)$ as real $s\to+\infty$. The result concerns the optimum at each scale, not a fixed codebook. On indexed unit-vector tuples the optimum exists by continuity on a finite product of compact spheres. If codewords are required to be distinct, the same limit follows: the lower bound is valid for all tuples, and the displayed upper configurations are distinct for sufficiently large scales.

## Lower bound

Suppose the uniform lower bound fails for some positive error margin. Then there are diverging scales $s=T^2$ and unit configurations whose energies remain below the target by that margin. Each score $T^2\langle x_i,x_j\rangle$ is bounded above, since the summands are nonnegative and $1+z\le e^z$. Compactness gives a single subsequence on which all $M$ vectors converge, and the bound on the scores makes all limiting off-diagonal inner products nonpositive.

Form the connected components of the graph of strictly negative limiting inner products. Different components are mutually orthogonal. A connected singular Gram block $G$ has a one-dimensional kernel with a strictly positive vector. In fact, for any nonzero $a\in\ker G$, the sign of the off-diagonal coefficients gives $|a|^T G|a|\le a^TGa=0$. Positive semidefiniteness implies $G|a|=0$. If a coordinate of $|a|$ were zero, its row equation would force every adjacent coordinate to be zero, and connectedness would propagate this to every coordinate. The same argument forbids any nonzero kernel vector with a zero coordinate. Hence two independent kernel vectors cannot exist, as one could subtract a multiple of the other to cancel one coordinate. Normalize the positive relation to sum to one. Each weight is at most $1/2$: for unit vectors, the norm of one weighted vector in the relation is at most the sum of the other weights.

If there are $s_0$ singular components, the rank is $M-s_0$. Put $d=s_0-k$, let $e$ be the excess of singular component sizes above two, and let $b$ be the number of sites in regular components. The rank bound gives $d\ge0$ and the site census gives $2d+e+b=13$, so $d\le6$. These statements are also formalized in [the rank census](lean/AWGNThirteenthRankCensus.lean).

The lower-bound argument splits according to this census:
- d=0 and d=1 use the generic physical-energy theorems. For d≥2, a nonempty regular part can be removed by the regular-frame deletion theorem; it projects and normalizes the actual configurations and controls the scaled scores. This leaves a previously treated diagonal from 4 to 12.
- With no regular part, d=2,3,4 use the generic residual-dimension arguments. For d=5, singular-component excess is exactly three; for d=6, it is exactly one. In the latter case one singular component has three sites and the others are antipodal pairs. The rank-five and rank-six compact reductions work with the whole positive dependent component, not a deletion of one vertex of the triple.
- The weighted reductions, dimensions and finite residual case exhaustion appear in the Lean modules. The geometry and shifted wrappers are checked together by the Lean entry points.

Each lower-bound reduction preserves the same target $4k(k-1)$; the compactification describes weighted limits of the component centers rather than replacing the actual finite-scale energy by just its limiting signs. In particular, the original singular triangle is retained as one weighted component. In the rank-six compact reduction, “pair” refers to two sites of a component of a *later* residual Gram matrix, not to original codewords in the singular triple. See [the outer reduction](lean/AWGNThirteenthCodimReduction.lean), [the rank-five close](lean/AWGNThirteenthCodimFiveClosed.lean), and [the rank-six compact entry](lean/AWGNThirteenthNonspanningDraft.lean).

For the final arithmetic, let $q$ count the singular simplex groups, $b$ the independent guards, $a$ the total size of the simplex tails, and $d$ the residual dimension. The label identities are $a+d+b=6$, $a+b+q=h$, $2q+b\le h$, and $q\ge2$. The retained shape excludes $h=9,b=0$, $b=1,q+6=h$, and $b=0,q+5=h$. Substitution gives the following exhaustive list of $(q,b)$ still needing geometric exclusions:

| $h$ | Remaining $(q,b)$ |
| --- | --- |
| 7 | $(2,1),(2,2),(2,3),(3,0),(3,1)$ |
| 8 | $(2,0),(2,2),(2,3),(2,4),(3,1),(3,2),(4,0)$ |
| 9 | $(3,2),(3,3),(4,1)$ |

The height-eight two-group induction covers the four $q=2$ entries in its row. The other entries use the previously verified guard and rank reductions in the geometric lower-bound entry. The [arithmetic replay](scripts/check_residual_census.py) checks the table and arithmetic coverage, not the geometric reductions.

## Upper bound and paper transfer

Let $g=13$, $h=s^{-2/3}$ for $s>0$, $P=gh^2$, and $F=(g-1)h^2$. In the standard basis use two vectors for each $1\le i\le k$ and one for each $1\le j\le g$:
$$
u_i^{\pm}=\frac{\pm(1-P)e_i-2h\sum_{j=1}^g e_{k+j}}{1+P},
\qquad
w_j=\frac{(1-F)e_{k+j}-2h\sum_{\ell\ne j} e_{k+\ell}}{1+F}.
$$
They are unit vectors because $(1-P)^2+4P=(1+P)^2$, and the same identity holds with $F$. Their four types of off-diagonal dot product are:
$$
\begin{array}{c|l}
(u_i^{\pm},u_{i'}^{\pm}),\ i\ne i' & 4P/(1+P)^2\\
(u_i^+,u_i^-) & [-1+6P-P^2]/(1+P)^2\\
(u_i^{\pm},w_j) & [-2h(1-F)+4(g-1)h^2]/[(1+P)(1+F)]\\
(w_j,w_{j'}),\ j\ne j' & [-4h(1-F)+4(g-2)h^2]/(1+F)^2 .
\end{array}
$$
Since $sh^2\to0$ and $sh\to+\infty$, the first scaled dot product tends to zero, and each other type tends to $-\infty$. There are $k(k-1)$ ordered choices of distinct pair indices and four sign choices. Thus this construction gives the upper limit $4k(k-1)$. The exact Lean implementation uses $h=b^{-2}$ with $b^3\le s<(b+1)^3$, which has the same two limit properties.

The optimal packing correlation is zero: an undeformed configuration of $k$ signed axes and $g$ singleton axes attains zero. If all pairwise dot products were strictly negative, a nonzero relation among the vectors could not have both signs: equating the positive sum and the negated negative sum and taking their dot product would give a negative squared norm. Nor could a one-sign relation have a zero coefficient, by dotting with that excluded vector. Two independent relations would then both have strictly positive coefficients after changing signs, and subtracting an appropriate multiple to cancel one coefficient would give a forbidden nonzero relation with a zero coefficient. The relation space therefore has dimension at most one, impossible for $M>n+1$. The [paper interface](lean/AWGNGeneralThirteenthPaperLimit.lean) applies the squeeze at $s=n\gamma/4$. Its exact normalized ML-error corollary takes the already-published bound in Eq. (34) as a hypothesis, and uses a limit-transfer proof; it does not reprove the Gaussian probability estimates. See [SOURCE.md](SOURCE.md).

The Python fixtures are independent checks of selected finite algebra and the upper construction. They are not the all-parameter proof.
