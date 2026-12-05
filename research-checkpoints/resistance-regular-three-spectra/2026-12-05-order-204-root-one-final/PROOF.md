# The order-204 degree-14/15 root-one candidate is impossible

Assume degrees 14 and 15 and Laplacian spectrum
\(0^1,1^9,12^{59},17^{135}\).
By the [equitable partition proof](../2026-12-05-order-204-root-one-equitable/PROOF.md),
the graph \(H\) induced by the 156 high vertices is 11-regular.
It has Gram matrix \(G_H=2I+A_H\), a principal submatrix of
\(G=17I-L\). By Cauchy interlacing, \(G_H\) has at most ten
eigenvalues strictly above five, because \(G\) has exactly those
of values 17 (once) and 16 (nine times) above five.

## Generalized line components

Use the classification and base weights as in the equitable
partition proof. An attachment vertex of degree 11 would require
a host of weight 13, but any host with an attachment pair has
weight at most 11. Hence these components are ordinary line
graphs. The base is simple and bipartite, and the endpoint degrees
of every edge sum to 13. In each connected base component the
degrees are therefore constant on each side, say \(a\le b\),
where \(7\le b\le12\). An edge is represented by \(e_i+e_j\).
If the component of \(H\) has \(m\) vertices, the incidence
matrix has \(m\) columns. On the \(m/b\) base vertices of
degree \(b\), the row Gram matrix has principal submatrix \(bI\).
Nonzero eigenvalues of the row and column Gram matrices agree,
so this component has at least \(m/b\ge m/12\) eigenvalues
strictly above five.

## Exceptional components

Let \(u_i\) be all graph vectors of \(G\), and
\(t=\sum_i u_i/17\). Its norm squared is 12 and it pairs to
one with all \(u_i\). For a high component \(C\) of order
\(m\), its projection equals \(\sum_{i\in C}u_i/13\): this
vector pairs to one with each high vector there because
\(2I+A_C\) has row sum 13. Thus the projected squared norm is
\(m/13\). The projection is a dual-lattice vector in the
component root lattice. The accompanying exact root-slice
enumeration applies this norm test, the slice cardinality cap,
and the necessary induced degree 11. It leaves only \(E_7\)
with \(m=26\) or \(E_8\) with \(m=26,52\).

For any such connected component the largest eigenvalue of
\(2I+A_C\) is 13, simple by irreducibility. It is positive
semidefinite, with trace \(2m\) and sum of squares of eigenvalues
\(15m\). If \(m=52\) and its rank is at most eight, its trace
104 would force all eight nonzero eigenvalues to be 13, a
contradiction. If \(m=26\), the nonprincipal eigenvalues sum
to 39 and have square sum 221. For rank at most seven there are
at most six nonzero nonprincipal eigenvalues, contradicting
\(39^2>6\cdot221\). For the remaining rank-eight case, pad the
nonprincipal list to length seven. Subtract five from each
entry. The seven differences sum to four and have square sum
six. If at most two were positive, their positive sum would
be at least four, requiring square sum at least eight by
Cauchy–Schwarz. Therefore at least three nonprincipal values
exceed five; including 13 there are at least four.

## Count over components

Each exceptional component has 26 vertices and contributes at
least four eigenvalues above five. If there are \(s\) such
components, ordinary line components contribute at least
\((156-26s)/12\) more. The sum is at least
\[
 4s+(156-26s)/12\ge13.
\]
This contradicts the interlacing bound of ten.
