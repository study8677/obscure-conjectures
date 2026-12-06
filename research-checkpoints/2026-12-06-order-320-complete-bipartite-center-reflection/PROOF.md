# Reflecting the frame center across a complete high component

This test applies to a complete bipartite high line base \(K_{A,B}\) in each of the four remaining order-320 spectra. We use \(a<b<c\) for the positive roots, \(h=c-2\) for the larger degree, and \(H\) for the total highs. The [projector-deficit proof](../2026-12-06-order-320-complete-bipartite-budgets/PROOF.md) gives the mixed-degree budget and its parity. The [low-mask capacity proof](../2026-12-06-order-320-complete-bipartite-mask-capacity/PROOF.md) gives the one-low triangle lower bound at every mark and the upper multiplicity of a mask from its projected norm. We supplement them with two constraints on the \(Q\) frame.

Let \(Q=cI-L\) be realized by vectors \(q_v\) and let \(F=\sum_v q_vq_v^\top\) be their operator on the span. Its eigenvalues are \(c-b,c-a,c\). Write \(g=\sum_v q_v/c\), so \(\|g\|^2=320/c=:C\), \(\langle g,q_v\rangle=1\), and \(g\) spans the \(c\)-eigenspace. Let \(U\) be the complete component's span and \(g_1\) the orthogonal projection of \(g\) onto it. As in the [center-refinement proof](../2026-12-06-order-320-complete-bipartite-center/PROOF.md),
\[
\|g_1\|^2=C_1=AB/(A+B).
\]
On a low mask of size \(i\) in the part of size \(m\), with \(n\) vertices in the other part, the product with \(g_1\) equals \(z=in/(A+B)\). We assign the all-hit mask to the \(A\)-part and omit the zero-hit mask.

## Two spectral tests

For a part of size \(m>1\), use its \(m-1\) dimensional contrast subspace of vectors supported on that part and summing to zero. These vectors are in \(U\) and orthogonal to \(g\). The \(AB\) high vectors in the component contribute \(n\) times the identity to the compression of \(F\) to the contrast space. Other highs are orthogonal to the entire component. A low mask in that part contributes trace \(i-i^2/m\), and one in the other part contributes zero. Since \(F\) on the orthogonal complement of the center has eigenvalues \(c-b,c-a\), the average contrast contribution of all lows must therefore lie between \(c-b-n\) and \(c-a-n\). Each low mask in this part contributes \(i(m-i)/(m(m-1))\) to that average.

Now reflect the center through the component, using \(g-2g_1\). It still has squared norm \(C\), and its inner product with \(g\) is \(C-2C_1\). Because \(F\preceq(c-a)I+a\,gg^\top/C\), its quadratic form is at most
\[
(c-a)C+a(C-2C_1)^2/C.
\]
Every high has product either \(1\) or \(-1\) with the reflected vector, as its support is inside this component or in an orthogonal high component. Each low mask has product \(1-2z\), including product one for a zero mask. Thus, taking one per vertex as the baseline, the sum over nonzero low masks of the increments \((1-2z)^2-1\) must be at most
\[
(c-a)C+a(C-2C_1)^2/C-320.
\]

## Exact finite contradiction

For a mask of size \(i\) the checker derives the norm square on the component plus the residual center line,
\[
q=i-i^2/(A+B)+(1-z)^2/(C-C_1).
\]
We use only components with \(C>C_1\). A mask is allowed only if \(q\le3\). Its multiplicity is at most \(320-H\) and, when \(q>1\), at most \(\lfloor2/(q-1)\rfloor\): \(f\) identical projections contribute \(f^2q\) to the squared norm of their sum while the full square is at most \(3f+f(f-1)\). If its \(in\) high hits exceed the maximum codegree of a low-low pair, its multiplicity is at most one, since distinct lows repeating that mask would share all those highs. The maximum low-low codegree bound is \(p(h-1)+bc/320+2(h-1)-b-c\) from the exact shifted-pairing Cauchy inequality; the edge adjustment is positive in these rows. Multiply the capacity by the number \(\binom mi\) of masks of that size to bound the size-group population \(x_i\). This is a relaxation because the capacities do not enforce coexistence.

Each such occurrence contributes \(in\) mixed incidences and \(in(n+i-2)\) one-low triangles at all marks of the component. Combining the exact incidence total, the one-low triangle lower bound and the two spectral tests above gives one linear equality \(E x=e\) and inequalities \(Gx\le g_0\) in the nonnegative size-group population counts. Let the upper capacities be \(C_i'\). The supplied certificate uses one signed integer \(u\) and a vector \(v\) of nonnegative integer multipliers indexed by the inequalities. An actual population would give \((uE+vG)x\le ue+v g_0\). Yet for any \(0\le x_i\le C_i'\), the left side is at least \(\sum_i C_i'\min(0,(uE+vG)_i)\). The replay computes a strictly positive gap in the opposite direction for all 96 row-and-shape pairs listed, without running a numerical solver. No conclusion is made for shapes not in this ledger.

In the 37/38 row the candidates \(K_{3,B}\) have odd \(B\ge9\); both \(B=21,23\) would leave fewer than eleven highs outside, and all \(9\le B\le19\) are in the ledger. In the 45/46 row the candidates have odd \(9\le B\le19\), and in the 57/58 least-root-four row even \(10\le B\le36\); all are in the ledger. Thus none of these three rows can have a complete high base with a part of size three, independently of the shapes of all other high components.
