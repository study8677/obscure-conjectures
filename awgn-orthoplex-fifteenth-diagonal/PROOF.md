# The fifteenth diagonal

For fixed integer $k\ge3$, let $n=k+15$ and $M=n+k$. Write
$E_s(X)=\sum_{i\ne j}\exp(s\langle x_i,x_j\rangle)$ for $M$ unit vectors in $\mathbb R^n$. We prove that its infimum tends to $4k(k-1)$ as real $s\to+\infty$. The result concerns the optimum at each scale, not a fixed codebook. On indexed unit-vector tuples the optimum exists by continuity on a finite product of compact spheres. If codewords are required to be distinct, the same limit follows: the lower bound is valid for all tuples, and the displayed upper configurations are distinct for sufficiently large scales.

## Lower bound

Suppose the uniform lower bound fails for some positive error margin. Then there are diverging scales $s=T^2$ and unit configurations whose energies remain below the target by that margin. Let $C$ bound the energies along this sequence. Each exponential summand is at most $C$ by nonnegativity, so all scores are at most $C-1$ by $1+z\le e^z$. Compactness gives a single subsequence on which all $M$ vectors converge, and the bound on the scores makes all limiting off-diagonal inner products nonpositive.

Form the connected components of the graph of strictly negative limiting inner products. Different components are mutually orthogonal. A connected singular Gram block $G$ has a one-dimensional kernel with a strictly positive vector. In fact, for any nonzero $a\in\ker G$, the sign of the off-diagonal coefficients gives $|a|^T G|a|\le a^TGa=0$. Positive semidefiniteness implies $G|a|=0$. If a coordinate of $|a|$ were zero, its row equation would force every adjacent coordinate to be zero, and connectedness would propagate this to every coordinate. The same argument forbids any nonzero kernel vector with a zero coordinate. Hence two independent kernel vectors cannot exist, as one could subtract a multiple of the other to cancel one coordinate. Normalize the positive relation to sum to one. Each weight is at most $1/2$: for unit vectors, the norm of one weighted vector in the relation is at most the sum of the other weights.

If there are $s_0$ singular components, the rank is $M-s_0$. Write $d=s_0-k$, let $e$ be the excess of singular component sizes over pairs, and let $b$ be the number of regular sites. Then $2d+e+b=15$ with $0\le d\le7$. The compact lower-bound argument treats $d=0,1$ directly. If $d\ge2$ and $b>0$, deleting the entire indexed regular frame reduces the gap to $15-b\in[4,14]$. This uses finite-scale normalization and scaled-score estimates, not just deletion of rows from a limit Gram matrix. The resulting gap is covered by the earlier diagonal results.

For $b=0$, the number of original singular groups is $k+d$ and their kept rows have rank $n-d$. The all-singular estimates for $d=2,3,4$ are independent of whether those groups are pairs. For $d=5,6,7$, use the weighted centroid compactification with the actual kept row rank $n-d$. In particular the rank-seven budget has one original three-site block and the other original blocks are pairs: we do not split that block or invoke an all-pairs hypothesis. The weight normalization of each original positive relation gives the same pairwise lower-bound factor four for every pair of disjoint centroid groups. The physical weighted reduction and the heavy-limit Gram geometry are stated for arbitrary all-singular indexed components with independent kept rows, so increasing $n-d$ by one leaves their residual dimensions and centroid-group counts unchanged.

The dimensional identity follows directly: count the same sites as $M=2s_0+e+b$, as $M=2k+15$, and subtract. There are $M-s_0=n-d$ kept directions, leaving exactly $d$ residual dimensions. In the all-singular branches with $d=5,6,7$, the number of original groups and kept directions are respectively $(k+5,k+10)$, $(k+6,k+9)$, $(k+7,k+8)$. In the last branch the budget forces $e=1$, so one group has size three and all others have size two. The normalized relation for that triple, rather than any fabricated pair, enters the centroid construction.

The factor four is a weighted Jensen bound. For disjoint original groups with normalized weights $a_i,b_j$ each at most $1/2$, one has $4a_i b_j\le1$. Thus the ordered cross block sum of exponentials is at least
$4\sum_{i,j}a_i b_j\exp(s\langle x_i,x_j\rangle)\ge4\exp(s\langle \sum_i a_i x_i,\sum_j b_jx_j\rangle)$. The lower-bound formalization works more generally with a nonnegative tangent minorant: for any scalar score $z$ it uses the affine inequality $1+z\le\phi(z)$ in place of Jensen where yielding a linear score suffices.

The auxiliary reductions classify the nonspanning heavy Gram shapes in these residual dimensions and construct witnesses in the original finite-scale centroids. They are instantiated at the new original dimensions rather than identifying the original configurations with those on a smaller diagonal. In the last rank-seven branch the tail rank plus the number of untouched guards is seven. If the compact step produces a positive circuit, rank plus orthogonal exterior guard counting forces exactly one group on its support; the rest are independent untouched guards. Retune that group and retain all others along the same subsequence. Orthogonality to absorbed guards follows from the positive predecessor relation and the disjoint compact cross estimates. The number of untouched guards strictly decreases. The residual target size and the tangent-energy lower bound are therefore unchanged.

For the formal entry points, see the [outer reduction](lean/AWGNFifteenthCodimReduction.lean), the [rank-five closure](lean/AWGNFifteenthFiveCodimFiveClosed.lean), [rank-six closure](lean/AWGNFifteenthSixLowerGivenRankSeven.lean), and [rank-seven closure](lean/AWGNFifteenthSevenDiagonalActualClosed.lean). The [global tangent-energy entry](lean/AWGNFifteenthDiagonalActualClosed.lean) combines these without an extra geometric hypothesis.

## Upper bound and paper transfer

Let $g=15$, $h=s^{-2/3}$ for $s>0$, $P=gh^2$, and $F=(g-1)h^2$. In the standard basis use two vectors for each $1\le i\le k$ and one for each $1\le j\le g$:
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

The optimal packing correlation is zero: an undeformed configuration of $k$ signed axes and $g$ singleton axes attains zero. If all pairwise dot products were strictly negative, a nonzero relation among the vectors could not have both signs: equating the positive sum and the negated negative sum and taking their dot product would give a negative squared norm. Nor could a one-sign relation have a zero coefficient, by dotting with that excluded vector. Two independent relations would then both have strictly positive coefficients after changing signs, and subtracting an appropriate multiple to cancel one coefficient would give a forbidden nonzero relation with a zero coefficient. The relation space therefore has dimension at most one, impossible for $M>n+1$. The [paper interface](lean/AWGNGeneralFifteenthPaperLimit.lean) applies the squeeze at $s=n\gamma/4$. Its exact normalized ML-error corollary takes the already-published bound in Eq. (34) as a hypothesis, and uses a limit-transfer proof; it does not reprove the Gaussian probability estimates. See [SOURCE.md](SOURCE.md).

The Python fixtures are independent checks of selected finite algebra and the upper construction. They are not the all-parameter proof.
