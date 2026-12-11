# The fourteenth diagonal

For fixed integer $k\ge3$, let $n=k+14$ and $M=n+k$. Write
$E_s(X)=\sum_{i\ne j}\exp(s\langle x_i,x_j\rangle)$ for $M$ unit vectors in $\mathbb R^n$. We prove that its infimum tends to $4k(k-1)$ as real $s\to+\infty$. The result concerns the optimum at each scale, not a fixed codebook. On indexed unit-vector tuples the optimum exists by continuity on a finite product of compact spheres. If codewords are required to be distinct, the same limit follows: the lower bound is valid for all tuples, and the displayed upper configurations are distinct for sufficiently large scales.

## Lower bound

Suppose the uniform lower bound fails for some positive error margin. Then there are diverging scales $s=T^2$ and unit configurations whose energies remain below the target by that margin. Each score $T^2\langle x_i,x_j\rangle$ is bounded above, since the summands are nonnegative and $1+z\le e^z$. Compactness gives a single subsequence on which all $M$ vectors converge, and the bound on the scores makes all limiting off-diagonal inner products nonpositive.

Form the connected components of the graph of strictly negative limiting inner products. Different components are mutually orthogonal. A connected singular Gram block $G$ has a one-dimensional kernel with a strictly positive vector. In fact, for any nonzero $a\in\ker G$, the sign of the off-diagonal coefficients gives $|a|^T G|a|\le a^TGa=0$. Positive semidefiniteness implies $G|a|=0$. If a coordinate of $|a|$ were zero, its row equation would force every adjacent coordinate to be zero, and connectedness would propagate this to every coordinate. The same argument forbids any nonzero kernel vector with a zero coordinate. Hence two independent kernel vectors cannot exist, as one could subtract a multiple of the other to cancel one coordinate. Normalize the positive relation to sum to one. Each weight is at most $1/2$: for unit vectors, the norm of one weighted vector in the relation is at most the sum of the other weights.

If there are $s_0$ singular components, the rank is $M-s_0$. For $d=s_0-k$, singular-site excess $e$ above pairs, and $b$ regular sites, the site count is $2d+e+b=14$. Thus $0\le d\le7$. The outer Lean reduction treats positive excess through the lower-rank reductions (when $d\le6$) and the seven-dimensional all-pair branch (when $d=7$, which forces $e=b=0$). The weighted compactification uses the actual coordinates at finite scales, not only the limiting Gram signs. Its independent and spanning singular cases are handled by the corresponding rank theorems.

In the remaining multisimplex branch, $q$ is the number of singular simplex groups, $a$ their total tail rank, $b$ the number of still unassigned guard vectors, and $h=a+b+q$ the initial heavy count. Existing lower-height and nonsaturated reductions leave $a+b=7$. The closing argument is uniform; it does not enumerate every order in which guards join groups.

1. Maintain an independent exterior frame of rank $n_0+7-b$ in the residual ambient space of dimension $n_0+7$. Every current compact group vector, finite singleton limit, and untouched guard is orthogonal to this frame, and the untouched guards remain independent. Each group retains a prepared actual family along the same strict clock.
2. The compact score reduction produces the required target or a minimal positive circuit of rank $j$. Its support has $j+1$ slots and its exterior is orthogonal to it. A circuit with two nonguard slots has at most $j-1$ guard slots, leaving at least $b-j+1$ guards out. Combine the exterior frame, $j$ independent circuit rows, and those outside guards to obtain more independent rows than the ambient dimension. A raw-only circuit is impossible by guard independence. Thus exactly one group is selected, together with a nonempty set of guards. Finite singleton slots cannot be selected because their compact weights are positive.
3. Normalize the positive relation at the group slot. Retune just this group with the selected raw sites while preserving the exact sample sequence for every unchanged group. The new probes consist of the old ones plus those guards. Original simplex probes are orthogonal to foreign compacts by the positive core relation. At later stages the zero-weight predecessor provides an opposing sponsor along the exact shared clock; selected raw guard limits and the predecessor have nonpositive inner products with foreign compacts, and their positive relation forces each to be zero. Therefore the new exterior frame and all cross-orthogonality requirements persist.
4. Since at least one guard is consumed at each retune, strong induction on the number of untouched guards terminates. The compact alternative yields a witness with the original target size $q+f$. In the saturated branch $h=q+7$, whence $q+f=r-2=k$. The ordered tangent-energy bound follows from this witness.

See the actual lower-bound entry, saturated configuration transition, and paper-facing limit in the Lean source archive. The Python replay checks finite label arithmetic only, independently of Lean's analytic proof.

## Upper bound and paper transfer

Let $g=14$, $h=s^{-2/3}$ for $s>0$, $P=gh^2$, and $F=(g-1)h^2$. In the standard basis use two vectors for each $1\le i\le k$ and one for each $1\le j\le g$:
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

The optimal packing correlation is zero: an undeformed configuration of $k$ signed axes and $g$ singleton axes attains zero. If all pairwise dot products were strictly negative, a nonzero relation among the vectors could not have both signs: equating the positive sum and the negated negative sum and taking their dot product would give a negative squared norm. Nor could a one-sign relation have a zero coefficient, by dotting with that excluded vector. Two independent relations would then both have strictly positive coefficients after changing signs, and subtracting an appropriate multiple to cancel one coefficient would give a forbidden nonzero relation with a zero coefficient. The relation space therefore has dimension at most one, impossible for $M>n+1$. The [paper interface](lean/AWGNGeneralFourteenthPaperLimit.lean) applies the squeeze at $s=n\gamma/4$. Its exact normalized ML-error corollary takes the already-published bound in Eq. (34) as a hypothesis, and uses a limit-transfer proof; it does not reprove the Gaussian probability estimates. See [SOURCE.md](SOURCE.md).

The Python fixtures are independent checks of selected finite algebra and the upper construction. They are not the all-parameter proof.
