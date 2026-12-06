# Order 320: the degree-36/37 least-root-two spectrum is impossible

We exclude the connected-graph spectrum with 320 vertices, 30 of degree 36 and 290 of degree 37, and positive Laplacian roots 2, 32, 40 of multiplicities 5, 95, 219. This does not settle the other order-320 spectra or the full conjectural question.

## 1. An integral rank-five frame

Write A for the adjacency matrix, D for the degree matrix, L=D−A, and J for the all-ones matrix. The spectral theorem and connectedness give
$$
L^3-74L^2+1424L-2560I=-8J,\qquad
P=(L-32I)(L-40I)-4J.
$$
The matrix P vanishes on the constant, 32- and 40-eigenspaces and equals 1140 times the identity on the 2-eigenspace. It is an integral Gram matrix of vectors p_u in R⁵ with ∑p_u=0 (because P1=0). The diagonal identity (L²)_{uu}=d_u²+d_u gives squared norms 16 at degree 36 and 18 at degree 37.

For every pair of distinct vertices, P_{uv}≥−4. Indeed write x=d_u, y=d_v, e=A_{uv}, c=(A²)_{uv}, and C=N(u)∩N(v). Expanding L² and L³ off the diagonal in the cubic identity gives
$$
(A^3)_{uv}=K e+(x+y-74)c+\sum_{w\in C}d_w+8,\quad
K=74(x+y)-(x^2+xy+y^2)-1424.
$$
For an adjacent pair there are at least x+y−1 three-step walks: the walks u→i→u→v and u→v→j→v share just u→v→u→v. Since d_w≤37, we get x+y−1≤K+(x+y−37)c+8. For degree pairs (36,36), (36,37), (37,37), respectively, K is 16, −19, −55, so c≥2,3,4. As P_{uv}=c+(72−x−y)e−4, adjacent entries are ≥−2 and nonadjacent entries are ≥−4.

## 2. Six high vectors surround the origin

Let K_H be the convex hull of the 290 vectors at degree 37. Their mean belongs to K_H and has norm at most 30·4/290=12/29 by the zero sum and the low-vector norms. Every convex combination of at most five high vectors, with nonnegative coefficients t_i summing to one, has squared norm at least
$$
18\sum_i t_i^2-4\sum_{i\ne j}t_it_j=22\sum_i t_i^2-4\ge22/5-4=2/5.
$$
But (12/29)²<2/5. If 0 were not interior to K_H, the point in K_H nearest to 0 would lie on a face of affine dimension at most four: if the point is nonzero use the supporting hyperplane perpendicular to it, if it is zero use a supporting hyperplane through 0. This also covers lower-dimensional hulls by taking their affine hyperplane. Carathéodory's theorem in that hyperplane would give a convex combination of at most five high vectors, a contradiction. For completeness, the convex-combination bound in affine dimension d follows by eliminating coefficients: any more than d+1 points have a nonzero affine dependence, so one can add a multiple of it to their coefficients, preserving the sum and combination, until one positive coefficient first reaches zero, and repeat.

Applying the same coefficient elimination in R⁵ to the origin gives six high vectors p_1,…,p_6 and strictly positive weights w_i summing to one with ∑w_ip_i=0. There cannot be fewer than six, so they are affinely independent; the zero affine hull relation and dimension five imply that they span R⁵.

## 3. The six-vector Gram has an exact weighted degree

Let G be their Gram and write G=22I−4J+E, where E has zero diagonal and nonnegative integer off-diagonal entries. Put d_i=∑_j E_{ij}, s=∑_{i<j}E_{ij}; then d_i≤s. The relation Gw=0 gives 22w_i+(Ew)_i=4, so w_i≤2/11 and, since the other five each have this upper bound, w_i≥1/11. Define z_i=2−11w_i. These numbers lie in [0,1], sum to one, and satisfy
$$
22z_i=2d_i-(Ez)_i,\qquad \sum_i d_i z_i=4s-22.
$$
The second equation and d_i≤s imply s≤7. The matrix H=22I+E is positive definite since for any real vector r,
$\lvert r^TEr\rvert\le\sum_i d_i r_i^2\le s\|r\|^2$;
this follows by applying $2|r_ir_j|\le r_i^2+r_j^2$ for each i<j. Since Hw=4·1 and ∑w_i=1, Cauchy–Schwarz for H gives
$$
24^2=(\mathbf1^THw)^2\le(\mathbf1^TH\mathbf1)(w^THw)=(132+2s)\cdot4.
$$
Thus s≥6.

If s=7 then ∑d_i z_i=6. The equation for z also shows z_i>0 precisely when d_i>0, since 2−z_j≥1. If the maximum degree is at most 6, every nonzero degree must then be 6, impossible because the sum of degrees is 14. Otherwise a vertex of degree 7 is incident to all positive edge weights. Let it be the center, with incident integer weights e_j to the five other vertices, so ∑e_j=7. The leaf equations give z_j=e_j(2−z_c)/22. Their sum is 1−z_c, so z_c=8/15 and z_j=e_j/15. Substitution in ∑d_i z_i=6 gives ∑ e_j²=34. But ∑ e_j² has the parity of ∑e_j=7. This excludes s=7.

Therefore s=6 and equality holds in Cauchy–Schwarz. The positive-definite H inner product implies w is a multiple of 1, hence w_i=1/6. The equations Hw=4·1 give d_i=2 for every i.

## 4. No degree-36 vector can coexist with this simplex

Take any low vector q. Write v_i=⟨p_i,q⟩. The six pairings are integers in [−4,16], the upper bound following from Cauchy–Schwarz and 18·16<17². Their sum is zero because ∑p_i=0. On the all-ones orthogonal complement the six-vector Gram is G=22I+E, and its eigenvalues there are at least 20 by the quadratic bound for E with all weighted degrees two. Since the six vectors span R⁵, this gives
$$
\sum_i v_i^2\ge20\|q\|^2=320.
$$
In detail, if B has the six vectors as columns, then BᵀB=G, Bᵀq=v, and the positive eigenvalues of BBᵀ and BᵀB agree: applying B or Bᵀ to a positive-eigenvalue eigenvector gives the nonzero corresponding eigenvector. Thus the bound holds and equality forces $Gv=20v$.

There is at least one positive v_i, as a nonpositive vector summing to zero could not have squared norm ≥320. Put T=∑_{v_i>0}v_i. If there is exactly one positive entry, T≤16 by the upper bound. If at least two entries are positive, at most four entries are negative and each is ≥−4, so T≤16 again. Each negative square is at most four times its magnitude, so
$\|v\|^2\le T^2+4T\le320$.
With more than one positive entry the first inequality is strict. Equality thus forces one entry 16, exactly four entries −4 and one zero. It also forces $Gv=20v$, equivalently $Ev=-2v$ as v sums to zero. At the entry 16 this is impossible: the corresponding row of E is nonnegative with sum two, hence $(Ev)_i\ge-8$, not −32. The contradiction excludes the entire spectrum.
