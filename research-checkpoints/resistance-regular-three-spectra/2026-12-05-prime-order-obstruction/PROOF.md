# Prime order excludes the three-positive-eigenvalue case

**Theorem.** Let (G) be a finite simple connected graph with a prime number
of vertices. If (G) is resistance-regular and its Laplacian has exactly
three distinct positive eigenvalues, then (G) is regular.

This settles the prime-order subcase of the existence question in §8,
item 2 of [Khan and Haidar, *Resistance-regular graphs need not be regular*,
arXiv:2611.21670v1](https://arxiv.org/abs/2611.21670v1). It does not settle
the composite-order case or their separate Conjecture 7.6.

## 1. Spectral identities

Let (n=|V(G)|), (L) be the Laplacian, (J) the all-ones matrix,
and (H=I-J/n) the orthogonal projection onto the mean-zero vectors.
Write the positive eigenvalues as (a<b<c), and put (S=a+b+c),
(P=ab+ac+bc), (Q=abc). The spectral theorem gives
[
L^3-SL^2+PL-QI=-QJ/n,qquad
Q L^dagger=L^2-SL+PH.
]
Indeed, the polynomial on the left in the first identity is zero
on the positive eigenspaces and equals (-Q) on the constants.
For the second identity, on each positive eigenvalue (t),
(t^2-St+P=Q/t); on constants both sides vanish.

The monic polynomial ((X-a)(X-b)(X-c)) has integer coefficients.
To see this without making an integrality assumption on the roots,
take the squarefree part of the monic integer characteristic
polynomial and divide out its one factor (X). This monic polynomial
has rational coefficients because both the greatest common divisor
with the derivative and division can be taken over (mathbb Q).
Its coefficients are algebraic integers because the roots are
algebraic integers. Rational algebraic integers are integers.
Consequently the left side of the cubic matrix identity has integer
entries, and (nmid Q).

Resistance-regularity says that (L^dagger) has constant diagonal.
It follows also from the resistance row sums, because
(R(u,v)=L^dagger_{uu}+L^dagger_{vv}-2L^dagger_{uv}) and
(L^daggermathbf 1=0). If (D) is a vertex degree, the second
matrix identity says that (D^2+(1-S)D+P(1-1/n)) is constant.
Assume that (G) is not regular. There are exactly two degrees
(d<e), and subtracting at these two degrees gives
(S=d+e+1). Also, (operatorname{tr}L=sum_v D_v) and
(operatorname{tr}L^2=sum_v(D_v^2+D_v)). At either degree
(S D-(D^2+D)=de), and hence
[
Soperatorname{tr}L-operatorname{tr}L^2=n d e. 	ag{1}
]

## 2. Basic root bounds

We have (dge2). A leaf (v) with neighbor (u) would give
(R(v,w)=1+R(u,w)) for every (w
e u,v): one unit of current
from (v) must first traverse its only edge. The two exceptional
terms cancel in the difference of resistance row sums, so their
difference would be (n-2>0). Here (nge5), since three distinct
positive eigenvalues require (nge4) and (n) is prime.

The complementary Laplacian (L_{ar G}=nI-J-L) is positive
semidefinite. Thus (cle n). A universal vertex (v) would give
(L(e_v-mathbf1/n)=n(e_v-mathbf1/n)), so
(L^dagger_{vv}=(1-1/n)/n). On the other hand, the average diagonal
is the sum of the (n-1) reciprocals of positive eigenvalues divided
by (n), and this is strictly greater than ((1-1/n)/n), because
all those eigenvalues are at most (n) and at least one is less.
This contradicts constant diagonal. In particular (ele n-2).

In fact (c<n). Otherwise the complement has exactly two distinct
positive eigenvalues (mu=n-a>
u=n-b), and is disconnected
since its nullity is at least two. Its components all have size at
least two because there are no universal vertices in (G).
The component carrying (mu) has size at least (mu); any other
component carries a positive eigenvalue and has size at least (
u).
These size bounds follow by applying the complementary Laplacian
identity inside a component of size (m), which bounds its
Laplacian eigenvalues by (m). But (mu+
u=2n-(a+b)>n):
indeed (a+b=d+e+1-n<n). This is impossible.

Finally (c>e+1). Use a mean-zero vector whose entries are (e)
at a vertex of degree (e), (-1) on its neighbors, and zero
elsewhere. Its squared norm is (e²+e), and the (e) edges
out of the chosen vertex contribute (e(e+1)^2) to the Laplacian
quadratic form. The vertex is not universal and (G) is connected,
so at least one edge joins its neighbors to the remaining vertices,
contributing strictly more. The largest eigenvalue bounds this
Rayleigh quotient from above. Thus (a+b=S-c<d).

## 3. Polynomial factorization

An irreducible cubic over (mathbb Q) would have all three roots
with the same multiplicity (m=(n-1)/3) in the characteristic
polynomial. This follows by factorizing that polynomial over
(mathbb Q): an irreducible factor is repeated with one exponent
and has distinct roots in characteristic zero. By (1),
(2mP=nde), so (P>3de/2).
Yet, if (t=a+b<d), then
(P=ab+t(S-t)le tS-3t^2/4<dS-3d^2/4=d(e+1)+d^2/4).
The strict inequality holds because
((d-t)[S-3(d+t)/4]>0).
Since (ege d+1) and (dge2), (d(e+1)+d^2/4le3de/2).
This rules out an irreducible cubic.

If all roots are integers, they are between (1) and (n-1);
their product cannot be divisible by the prime (n). The remaining
factorization is one integer root (j) and a conjugate pair
(alpha<eta) with integer sum (A) and product (B).
Let their multiplicities be (u,r,r), with (u,rge1) and
(u+2r=n-1). By (nmid jB) and (0<j<n), write (B=nk).
In spectral coordinates (1) becomes
[
n d e = (u+r)jA+2rB .
]
Reducing modulo (n), neither (u+r) nor (j) is divisible by
(n), so (nmid A). Since each conjugate lies strictly between
0 and (n), (A=n). The largest root cannot be (j): the two
smaller roots would then sum to (n>d). Thus (eta=c).

## 4. The contradiction

Put (x=n-1-e, y=n-1-d). These integers satisfy
(0<x<y, j=n-1-x-yge1), and (2xle n-3).
The identity above, after dividing by (n) and using (u+2r=n-1),
yields
[
xy=de-(n-1)j=r(2k-j).
]
Moreover (eta>e+1=n-x) implies (0<alpha<x); therefore
(nk=alpha(n-alpha)<x(n-x)). To justify strictness, the difference
is ((x-alpha)(n-x-alpha)>0) since (2x<n).
All terms in (r(2k-j)) are positive, and (2rle n-3) because
(n) is odd and (u=n-1-2r) is a positive even integer. It follows that
[
2nxy=2nr(2k-j)
  le (n-3)n(2k-j)
  < (n-3)igl(2x(n-x)-njigr).
]
But substitution of (y=n-1-x-j) gives exactly
[
(n-3)igl(2x(n-x)-njigr)-2nxy
   =-2x(2n-3x)-nj(n-2x-3)<0.
]
The first term is strictly negative and the second is nonpositive
by (0<x, 2xle n-3). This is the opposite inequality, finishing
the proof. (square)
