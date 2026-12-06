# Excluding orders 322 and 323

This is the same nonregular resistance-regular graph problem with exactly three distinct positive Laplacian eigenvalues as in the [order 316–321 screen](../2026-12-06-orders-316-321-first/PROOF.md). The two C++ enumerators implement the same necessary characteristic-cubic, trace, projector, and local codegree/triangle tests used there, one by root multiplicities, the other by degree populations. Here they both reproduce the [exact roster](certificates/roster.txt): seven integral-root rows at order 322 and no row at order 323. They test the split and integer-plus-quadratic root cases.

For completeness the replay separately tests the irreducible cubic. Its three roots are conjugate, so the characteristic polynomial must give them a common multiplicity \(r=(n-1)/3\), already impossible for order 323. For degree pair \(l<h\) with \(H\) high vertices, let \(S=l+h+1\) be the sum of the three roots. Indeed the projector identity for \(L^\dagger\) gives a constant diagonal of \(L^2-SL\), whose two distinct degree values force this sum. Then \(\operatorname{tr}(L)=rS=nl+H(h-l)\), even, and
\[
\operatorname{tr}(L^2)=(n-H)l(l+1)+Hh(h+1)
 =r(S^2-2P_2),
\]
where \(P_2\) is the pairwise root sum, a positive integer. The independent Python loop checks all simple-graph degree bounds \(1\le l<h\le n-1\), using the first trace to compute the only possible \(0<H<n\). No row at 322 meets these necessary integer conditions.

In every retained order-322 row the least root \(a\) is simple. With the other roots \(b,c\) the matrix
\[
P=(L-bI)(L-cI)-(bc/n)J
\]
annihilates the constant subspace and both other positive eigenspaces. Its eigenvalue on the \(a\) eigenspace is \((b-a)(c-a)>0\), so it is positive semidefinite of rank one. The checker confirms \(bc/n\) is an integer in every row, making all entries of \(P\) integral. Its diagonals at each of the two degree classes are
\[
A(d)=d^2+d-(b+c)d+bc-bc/n .
\]
A mixed pair has zero two-by-two principal minor, so its integral pairing must square to \(A(l)A(h)\). Each product is positive but not a square, as checked by the exact integer square root in the [ledger](certificates/rank-one.txt). This rejects all seven order-322 rows and finishes both orders.
