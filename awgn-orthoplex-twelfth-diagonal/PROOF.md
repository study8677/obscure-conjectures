# The twelfth diagonal

For fixed integer $k\ge3$, let $n=k+12$ and $M=n+k$. Write
$E_s(X)=\sum_{i\ne j}\exp(s\langle x_i,x_j\rangle)$ for $M$ unit vectors in $\mathbb R^n$. We prove that its infimum tends to $4k(k-1)$ as real $s\to+\infty$. The result concerns the optimum at each scale, not a fixed codebook. On indexed unit-vector tuples the optimum exists by continuity on a finite product of compact spheres. If codewords are required to be distinct, the same limit follows: the lower bound is valid for all tuples, and the displayed upper configurations are distinct for sufficiently large scales.

## Lower bound

It suffices to work at square scales $s=T^2$. If uniformity failed, there would be unit codebooks at a diverging sequence of $T$ with energies bounded above and staying a fixed positive amount below $4k(k-1)$. Every ordered term is nonnegative and $e^z\ge1+z$, so each scaled off-diagonal inner product is uniformly bounded above. After taking subsequences, the unit vectors converge to a nonacute limiting code. The Lean reduction keeps track of the limit and the actual prelimit pair scores; a test solely on the signs of limiting dot products does not suffice.

The limiting Gram matrix splits into mutually orthogonal connected components. Here a singular component contributes one positive dependency; independent components can be deleted by the frame-deletion bound. Count retained dimensions after this deletion. In codimension at most four, earlier bounds close the case; for the two largest codimensions the proof explicitly classifies the remaining bounded-profile configurations. The established exclusions (including all-singular rank-five and full-rank one-guard cases) are passed from the actual component census to the final callback rather than assumed of arbitrary labels. The arithmetic at the end leaves no further profile. See [the geometric lower-bound entry](lean/AWGNTwelfthDiagonalActualClosed.lean).

In the two height-eight profiles with two prepared groups, the existing normal axes together with the independent unused guards span the ambient space. On this complement, each zero-weight compact group ray is a nonpositive combination of the unused guards. A minimal positive circuit cannot involve both group rays: writing these rays as $-D\alpha$ and $-D\beta$ with $\alpha,\beta\ge0$, a relation with positive group coefficients $p,q$ and guard coefficients $u$ implies $u=p\alpha+q\beta$ by independence. Thus the second group and the guard support of $\beta$ already give a proper positive dependency, contrary to minimality. A circuit cannot consist only of independent guards, so exactly one group absorbs a nonempty subset of them.

The absorption is performed with positive normalized weights on the actual vectors. It retains the calibrated old probes, adds the selected guard directions, and preserves the relative bounds needed to compare projected and actual scores. For the untouched group, the old opposite ray of an absorbed aggregate provides a disjoint sponsor. The cap on cross-scores and each individual guard polar inequality force orthogonality to each absorbed guard (positivity of every coefficient rules out cancellations among nonpositive terms). These certificates can be restricted along further common subsequences. Thus the same invariant holds after each absorption, with strictly fewer unused guards, or the compact branch already yields all required target scores. This is the induction in [the two-group solver](lean/AWGNFullGuardDuoSolve.lean), whose geometric state [is initialized here](lean/AWGNTwelfthFullGuardDuoEntry.lean). Exact source proofs for the other height and rank cases are in the transitive Lean closure.


For the final arithmetic, let $q$ count the singular simplex groups, $b$ the independent guards, $a$ the total size of the simplex tails, and $d$ the residual dimension. The label identities are $a+d+b=6$, $a+b+q=h$, $2q+b\le h$, and $q\ge2$. The retained shape excludes $h=9,b=0$, $b=1,q+6=h$, and $b=0,q+5=h$. Substitution gives the following exhaustive list of $(q,b)$ still needing geometric exclusions:

| $h$ | Remaining $(q,b)$ |
| --- | --- |
| 7 | $(2,1),(2,2),(2,3),(3,0),(3,1)$ |
| 8 | $(2,0),(2,2),(2,3),(2,4),(3,1),(3,2),(4,0)$ |
| 9 | $(3,2),(3,3),(4,1)$ |

The height-eight two-group induction covers the four $q=2$ entries in its row. The other entries use the previously verified guard and rank reductions in the geometric lower-bound entry. The [arithmetic replay](scripts/verify_residual_census.py) checks the table and arithmetic coverage, not the geometric reductions.

## Upper bound and paper transfer

Let $g=12$, $h=s^{-2/3}$ for $s>0$, $P=gh^2$, and $F=(g-1)h^2$. In the standard basis use two vectors for each $1\le i\le k$ and one for each $1\le j\le g$:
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

The optimal packing correlation is zero: an undeformed configuration of $k$ signed axes and $g$ singleton axes attains zero. If all pairwise dot products were strictly negative, a nonzero relation among the vectors could not have both signs: equating the positive sum and the negated negative sum and taking their dot product would give a negative squared norm. Nor could a one-sign relation have a zero coefficient, by dotting with that excluded vector. Two independent relations would then both have strictly positive coefficients after changing signs, and subtracting an appropriate multiple to cancel one coefficient would give a forbidden nonzero relation with a zero coefficient. The relation space therefore has dimension at most one, impossible for $M>n+1$. The [paper interface](lean/AWGNGeneralTwelfthPaperLimit.lean) applies the squeeze at $s=n\gamma/4$. Its exact normalized ML-error corollary takes the already-published bound in Eq. (34) as a hypothesis, and uses a limit-transfer proof; it does not reprove the Gaussian probability estimates. See [SOURCE.md](SOURCE.md).

The Python fixtures are independent checks of selected finite algebra and the upper construction. They are not the all-parameter proof.
