# First exact exclusions at orders 324 and 325

The [independent spectral screens](../2026-12-06-orders-322-323-closed/PROOF.md) produce identical split and quadratic root rosters, with 84 rows at 324 and 19 at 325. The [rank-one square and sign tests](../2026-12-06-orders-302-306-rank-one/PROOF.md) leave 57 and 10 rows. For the rank-two rows among those survivors, the following frame equations prove 15 and 4 further exclusions, respectively.

For a rank-two row let the positive roots be \(a<b<c\), with multiplicity two at \(a\). Put \(G=n(L-bI)(L-cI)-bcJ\) and \(D=n(b-a)(c-a)\). The constant vector and both other eigenspaces are in the kernel, so \(G\) is a centered positive semidefinite Gram with nonzero eigenvalue \(D\), of multiplicity two. If \(f_v\) are its vectors in \(\mathbb R^2\), then
\[
\sum_v f_v=0,\qquad \sum_v f_v f_v^\top=D I_2.
\]
Its two high/low diagonal values are learned directly from \(G_{vv}=n(d_v^2+(1-b-c)d_v+bc)-bc\).

If low norms are positive there exists an independent mixed pair: otherwise a nonzero low would force every high to be parallel to it, and a nonzero high would then force every low to be parallel as well. If low norms are zero, choose two independent highs instead. Let the two anchors have diagonals \(A,B\) and dot \(p\), with \(d=AB-p^2>0\). For any pair of distinct vertices with degrees \(d_i,d_j\), an allowable Gram product \(q\equiv -bc\pmod n\) must satisfy the norm bound and admit an edge bit \(\epsilon\in\{0,1\}\) such that the integer codegree
\[
K=(q+bc)/n-(b+c-d_i-d_j)\epsilon
\]
lies in \([\max(0,d_i+d_j-2\epsilon-(n-2)),\,\min(d_i,d_j)-\epsilon]\). This interval counts common neighbors inside the \(n-2\) vertices other than the endpoints. The replay enumerates these allowable products exactly, first for the two anchors and then for all pairs involving an anchor.

A vertex of degree class \(j\), diagonal \(N_j\), and anchor dot products \(x,y\) has the necessary equality
\[
 Bx^2-2pxy+Ay^2=N_j d .
\]
Conversely these products specify a unique vector in the anchor plane. The allowed population types are the two compulsory anchor types together with all such exact product pairs compatible with the distinct anchors. For two types with products \(x,y\) and \(z,w\), their Gram product is \((Bxz-p(xw+yz)+Ayw)/d\). If a type could not have this product with itself for two distinct vertices, its population is at most one. Otherwise its capacity is the population of its degree class. Each compulsory anchor type has population at least one, and all other types have lower bound zero. The verifier imposes no mutual-neighbor constraints beyond these necessary boxes.

If \(u_t\) is the population of a type with products \(x_t,y_t\), class counts give two equations and the centered frame gives \(\sum u_t x_t=\sum u_t y_t=0\). Its frame operator gives
\[
\sum u_t x_t^2=DA,\quad\sum u_t x_ty_t=Dp,\quad\sum u_t y_t^2=DB .
\]
The checker builds these seven exact equations \(Eu=e\). An integer vector of signed multipliers refutes a given anchor pairing if the exact minimum of its combined linear form over the population box exceeds its value on \(e\). Every pairing must be refuted to close a spectrum. The rank-two replay certifies 875 pairings at 324 and 223 at 325; 45 and six remain unexcluded among rank-two spectra. This leaves 42 spectral rows at order 324 and six at 325 after both rounds of tests. Retained rows are necessary candidates only, not graph realizations.

The equal-multiplicity irreducible cubic is also impossible independently of enumeration. If all positive roots have multiplicity \(r=(n-1)/3\), the two traces (using \(d^2+d=(l+h+1)d-lh\) at \(d=l,h\)) give the pairwise root product sum \(P_2=nlh/(2r)>3lh/2\). The largest eigenvalue \(c\) is at least \(h+1\) by the star at a maximum-degree vertex, so \(x=a+b\le l\) since \(S=l+h+1\). Then \(P_2=ab+xc\le xS-3x^2/4\le l(h+1)+l^2/4\), the quadratic being increasing for \(0\le x\le l\). For the necessary degree range \(h>l\ge3\) this upper bound is less than \(3lh/2\), a contradiction.
