# Excluding the five- and six-pair hosts with 28 half-lows

The [previous checkpoints](../2026-12-06-order-315-27-28-a5-fourpair-excluded/PROOF.md) leave only \((J,p)=(12,5),(12,6),(14,6)\) for an opposite-pair marked high, all with \(B=28\) half-lows. Their paired sign matrix \(S\) satisfies \(\mathbf1^{\mathsf T}S=0,\ S^{\mathsf T}S=28I,\ AS=4S\) on the half-low induced graph. These relations follow from the earlier sign-frame argument at Rayleigh quotient nine. Neither residual proof below uses unpaired coordinates.

For a row \(y\), set \(z=\langle y,x\rangle\) for each other row and \(e\in\{0,1\}\) for adjacency. The sums on this row of \(z,z^2,ez\) are respectively \(-p,28p-p^2,4p\), with 27 other rows.

## Five paired axes

Use the pointwise bound \(ez\le(z^2+4z+3)/8\). Its row sum upper bound is 22, whereas the required sum is 20: the deficit is two. For \(|z|=5\) there is a baseline deficit of one (taking an edge at positive dot, a nonedge at negative dot); for \(|z|=1,3\) the baseline is zero. A wrong sign choice adds \(|z|\). Hence no wrong choice at \(|z|\in\{3,5\}\) is possible, and the only freedom consists of wrong choices at \(|z|=1\).

Normalize each sign row by its first sign, representing its antipodal class by \(h=(1,h_1,\ldots,h_4)\), where \(h_i=\pm1\). The population \(m(h)\) of a class is at most three, because each other member costs one baseline deficit. The Fourier characters of degrees one and two on the four-bit support have zero population sums, by the pair orthogonality of the original five columns. Thus Fourier expansion (the characters are an orthogonal basis) gives
\[
 16m(h)=28+\Big(\prod_{i=1}^4 h_i\Big)\Big(\beta+\sum_{i=1}^4\alpha_i h_i\Big).
\]
The coefficients are integers because they are signed population sums. Comparing the equation at two strings related by flipping coordinates \(i,j\) gives \(2(\alpha_i h_i+\alpha_j h_j)\equiv0\pmod{16}\), since parity is unchanged. Varying their signs shows that each \(\alpha_i\) is a multiple of four and all have the same residue modulo eight. Also \(\lvert\beta\rvert+\sum_i|\alpha_i|\le28\): it is the maximum over \(h\) of the absolute value of the parenthesized expression, and \(0\le m(h)\le3\). These necessary restrictions and integrality leave 96 population tables in the exact replay.

Fix an occupied class and its normalized row \(y\). The sum of the sign-optimal neighbors is
\[
 \tfrac12\sum_h m(h)\operatorname{sgn}(\langle y,h\rangle)h-y.
\]
Indeed \(y\cdot x\) is never zero, the overall sign-vector sum is zero, and \(\operatorname{sgn}(\langle y,x\rangle)x\) is invariant under replacing \(x\) by \(-x\). The last term removes the self occurrence. The desired sum is \(4y\). A wrong choice on a class \(h\) changes this neighbor sum by \(-\operatorname{sgn}(\langle y,h\rangle)h\), again independent of the orientation of the other row. For a negatively oriented row in the class of \(y\), both the required correction and all possible changes are negated, so the same class multisets apply.

There must be exactly \(3-m(y)\) wrong choices at \(|\langle y,h\rangle|=1\), since the other \(m(y)-1\) units of the row deficit are the unavoidable same-class deficits. Enumerate the allowed correcting multisets, never using a class more times than its population. This leaves 16 population tables. Finally, wrong choices are symmetric between pairs of vertices: the total directed usage of class \(h\) by class \(y\) must equal the reverse usage. For each class, enumerate the aggregate multisets obtained by assigning a valid row correction to each of its \(m(y)\) rows and require these integer equalities. The exact replay finds no remaining population table. This rules out the five-pair mode.

## Six paired axes

Use the pointwise bound \(ez\le z^2/12+z/2+2/3\); it holds at every even \(z\) between \(-6\) and 6. Its row-sum upper bound is 26 and the required sum is 24, again a deficit of two. At dots of absolute value zero or six, the baseline deficit is \(2/3\); at absolute value two or four it is zero. A wrong sign choice on a nonzero dot adds its absolute value. Thus the combined count at absolute values zero and six is either zero (one wrong choice at absolute value two) or three (no wrong choices).

Let \(a,b,c,d\) be the counts at absolute values \(0,2,4,6\). The count and second-moment equations are \(a+b+c+d=27\) and \(4b+16c+36d=132\). Together with \(a+d\in\{0,3\}\), they give only \((0,25,2,0),(2,24,0,1),(3,21,3,0)\). In length six the opposite-parity rows are exactly the rows at absolute values zero or four (the odd Hamming distances one, three and five). Every row therefore sees either two or six opposite-parity rows. Both parities must occur, but then each parity has at most six rows, contrary to the total 28.

This excludes both six-pair modes. Hence no marked high in the \(27/28\) spectral row can have an opposite partner. The ordinary non-opposite-pair marks still require separate work.
