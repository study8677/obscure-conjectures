# Refined rank caps for the exceptional high components

Use the [exceptional Gram and dual-lattice setup](../2026-12-07-exceptional-component-dual-cost/PROOF.md). A high component consists of m norm-squared-two vectors (g_i) spanning dimension r, with pair dots zero or one. Its span projection of the common vector is (P), which pairs to one with every (g_i) and has cost (C=|P|^2>0). We use the fixed hyperplane to improve the usual symmetric-tensor bound and specify its equality condition.

Set (u=1/C), (n=r-1), and (v_i=g_i-uP). The (v_i) lie in (P^perp), of dimension n, on the sphere of squared radius (R=2-u). Their pair dots are (A=1-u) or (B=-u). In dimension (n≥1), use the feature vector consisting of the constant 1, the n coordinates of (v_i), and the coordinates of the traceless symmetric matrix (v_iv_i^	op-(R/n)I) in an orthonormal basis. The number of features is
[
D=1+n+igl(n(n+1)/2-1igr)=n(n+3)/2.
]
Let (Phi) have these feature rows and (Lambda) be diagonal with weight (lambda_0=AB+R^2/n) on the constant, (lambda_1=-(A+B)) on the linear coordinates, and one on the traceless coordinates. The Frobenius dot of the latter is ((v_icdot v_j)^2-R^2/n). Consequently
[
 (PhiLambdaPhi^	op)_{ij}
   =(v_icdot v_j-A)(v_icdot v_j-B)
   =2delta_{ij}.
]
In particular (m≤D). If (m=D), then (Phi) is square invertible, (Lambda) is positive definite by congruence and (Phi^	opPhi=2Lambda^{-1}). The constant column has squared length m, so (lambda_0=2/m). Substitution gives
[
 (n+1)u^2-(n+4)u+4-rac4{n+3}=0.
]

Apply this at the three exceptional ranks:
- **E6 (r=6, n=5):** (D=20). Equality would give (12u^2-18u+7=0), with discriminant −12. Thus (m≤19).
- **E7 (r=7, n=6):** (D=27). Equality gives (63u^2-90u+32=0), whose roots are (2/3) and (16/21). The latter would give cost (21/16<3/2), below the earlier dual-lattice minimum. Therefore a 27-root component has cost exactly (3/2), and the cap above minimum cost is 26.
- **E8 (r=8, n=7):** (D=35). Equality gives (40u^2-55u+18=0), with discriminant 145. This is not a rational square, as (12^2<145<13^2) and an integer that is the square of a rational number is the square of an integer. Here u is rational: choose independent high vectors as a basis, solve their invertible integer Gram system for the unique span vector having all-one dots, and compute its norm. Thus (m≤34).

For the two order-325 rows, combine the E7 result with the [minimum-cost cap of 21](../2026-12-07-order-325-minimum-e7-cap21/PROOF.md). In these rows an E7 component has at most 26 highs, with the stronger cap 21 at the minimum cost. These are component bounds, not exclusions of any entire row.
