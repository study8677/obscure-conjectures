# Excluding the eleven-high host using the 21-eigenspace

By the [preceding certificate](../2026-12-06-order-315-27-28-a5-host11-all-pendant/PROOF.md), an eleven-high host can have only pendant ports. The eleven high vertices form a clique with no outside high neighbors, and their least-root \(P\)-vectors all coincide. Let \(r\) count the outside vertex's neighbors in the clique and \(x\) be its pairing with the common \(P\)-vector. Outside highs have \(r=0\).

Let \(E_0,E_5,E_{21},E_{30}\) be the Laplacian orthogonal projections. The two previously used matrices are
\[
 P=400E_5,\qquad Q=30E_0+25E_5+9E_{21}.
\]
Thus the positive semidefinite Gram \(W=9E_{21}\) is \(Q-P/16-(2/21)J_{\rm all}\). Its host block is \(I+(13/84)J_{\rm host}\), since distinct clique highs are adjacent, the \(Q\)-diagonal is two, and \(P_{ij}=12\) throughout the host block.

For an outside vertex with incidence vector \(s\in\{0,1\}^{11}\) toward the host, its \(W\)-pairing vector to the clique is \(s-(x/16+2/21)\mathbf1\). Split it orthogonally into the sum-zero contrast and the all-ones direction. The contrast has squared norm \(r-r^2/11\), and the all-ones part has squared norm \((r-11(x/16+2/21))^2/11\). The clique Gram eigenvalue on the all-ones direction is \(1+11\cdot13/84\); on contrasts it is one. The squared projection onto the clique span in \(W\) is therefore
\[
 r-\frac{r^2}{11}+\frac{(r-11(x/16+2/21))^2}{11(1+11\cdot13/84)}.
\]
It cannot exceed the \(W\)-diagonal: \(3-7/16-2/21\) for a low, or \(2-12/16-2/21\) for an outside high. This is an exact rational constraint in addition to the original integral \(P\)-pairing bounds. For lows with \(r<11\), those bounds are \(r-2\le x\le9\); at \(r=11\) they are \(4\le x\le9\). Outside highs have \(-2\le x\le12\).

There are 63 permitted feature columns \((\mathbf1_{\rm low},\mathbf1_{\rm high},r,r^2,rx,x,x^2)\). Their sum must be \((196,108,198,1298,1716,-132,3216)\), the same clique moments with zero weight-three ports. The integer row \((64,64,201,146,-201,96,32)\) pairs nonnegatively with every permitted column, but gives \(-5914\) at the target, as checked by the exact replay. This excludes the host.

Together with the preceding weight bounds, every host in a realizable ordinary marked component would have weight at most ten. Forty marked modes remain; the 27/28 spectral row is still open.
