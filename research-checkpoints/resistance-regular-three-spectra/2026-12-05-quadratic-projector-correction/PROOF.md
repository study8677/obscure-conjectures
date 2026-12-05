# Sign of the smaller conjugate-root projector

Suppose a connected graph has three distinct positive Laplacian
eigenvalues, one integer (j) and a quadratic conjugate pair
(alpha<eta). Let (L) be its Laplacian and
(H=I-J/n) the projector on the mean-zero subspace. By evaluating
on the four distinct eigenspaces, the orthogonal projector at
(alpha) is
[
E_alpha =
rac{L^2-(j+eta)L+jeta H}{(alpha-j)(alpha-eta)}.
]
At a vertex of degree (d), its numerator multiplied by (n>0)
equals (X+Yeta), where
[
X=n(d^2+d-jd),quad Y=(n-1)j-nd.
]
The factor (alpha-eta) is negative regardless of where (j)
lies among the roots. Therefore (E_alpha(v,v)ge0) requires
[
operatorname{sgn}(X+Yeta)operatorname{sgn}(alpha-j)le0.
]
The old enumerators instead rejected a **negative** product.
The correct rule is to reject a **positive** product. For the
other conjugate root, the gap factor (eta-alpha) is positive;
its old check is unchanged.

The exact regression fixture is the path on four vertices, with
(j=2) and conjugate positive roots (2pmsqrt2). At degree one
the numerator times (n) for (E_alpha) is (2eta>0); at
degree two it is (8-2eta>0). The denominator is positive,
yet the old test rejects both diagonal entries. The path is only
a projector fixture; it is not being proposed as resistance-regular.

The scalar multiplication sign and the incompatibility with the old
test when the projector diagonal is positive are verified in Lean.
The full spectral candidate enumeration remains an exact C++ replay,
not a full formalization of the graph theorem.
