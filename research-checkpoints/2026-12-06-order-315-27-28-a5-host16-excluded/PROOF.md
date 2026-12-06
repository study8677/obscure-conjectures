# The weight-16 host with eight opposite pairs is impossible

Use the [opposite-pair host checkpoint](../2026-12-06-order-315-27-28-a5-attached-six-left/PROOF.md) and its notation for \(Q=30I-L\). The retained mode \(J=16,p=8\) has sixteen highs on the host, all in opposite pairs, and \(k=14\) low neighbors of each high. The two highs in any opposite pair have fourteen common high neighbors, already reaching the nonedge cap 14. Thus no low sees both, and there are exactly 28 half-integral low vectors at the host. These are all the vertices of low degree having nonzero coordinate on an opposite-pair axis: an integral vector must pair by zero or one with both opposite roots, forcing that axis coordinate to be zero; any half-integral vector has host coordinate \(1/2\) and sees exactly one of the pair. Nor can any high outside the host use a paired axis.

Write \(S\) for the \(28\times8\) matrix of half-low signs on the eight paired axes. A column has fourteen entries of each sign by the mixed degrees. Any two attached highs at distinct paired axes are adjacent and have \(16-4=12\) common highs. Their cap 19 leaves at most seven common lows. For any two columns, the four quadrant populations are therefore at most seven each, and sum to 28, so all equal seven. Consequently \(\mathbf1^{\mathsf T}S=0\) and \(S^{\mathsf T}S=28I\).

Let \(T=\sum_v q_vq_v^{\mathsf T}\) be the \(Q\) frame operator on the span of the Gram vectors. Its eigenvalues are the nonzero eigenvalues of \(Q\): 30, 25 and 9. On any paired axis \(u\), the Rayleigh quotient is \(2+28/4=9\), because the only nonzero coordinates on that axis are the two high entries \(\pm1\) and the 28 half-low entries \(\pm1/2\). The axis is in the span of the highs (take the difference of the pair). Equality at the least eigenvalue implies \(Tu=9u\), so its coordinate vector on vertices is an eigenvector of \(L\) at eigenvalue 21.

For a half-low \(y\) with sign \(\sigma\) on that axis, its complete neighbor sum in the coordinate is \((27-21)\sigma/2=3\sigma\). Its sole high neighbor with nonzero entry on the axis contributes \(\sigma\). The other nonzero contributions are its half-low neighbors. Thus for the half-low induced adjacency \(A\), \(AS=4S\).

The nine local half-integral axes (the host and all eight paired axes), and the additional center projection from the previous packet, force half-low edge distances in \(\{2,3,4\}\), and nonedge distances in \(\{4,5,6\}\). Fix a sign row \(y\) of \(S\). Let \(a,b,c,d,e\) count the other rows at distances \(2,3,4,5,6\), respectively. Their signed dot products with \(y\) are \(4,2,0,-2,-4\). The row relation \(AS=4S\) gives \(4a+2b=32\), since distance four contributes zero either way, and distances two and three necessarily contribute. Balance and orthogonality of the columns give
\[
 4a+2b-2d-4e=-8,\qquad
 16a+4b+4d+16e=28\cdot8-8^2=160.
\]
The total count is 27. Equivalently \(2a+b=16\), \(d+2e=20\), and \(a+e=2\). Hence \(b+d=32\) and \(c=27-2-32=-7\), impossible. The replay checks the same integer contradiction by enumerating the moment tuples.

This excludes \((J,p)=(16,8)\). Five opposite-pair modes remain from the preceding packet; the ordinary non-opposite-pair modes are separate.
