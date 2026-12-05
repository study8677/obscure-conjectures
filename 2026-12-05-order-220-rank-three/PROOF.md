# Projections of rank three at order 220

The [order-220 roster](../2026-12-05-orders-216-220-screens/PROOF.md)
includes degree-26/27 with 150 lows and 70 highs and roots
(2,22,30), and degree-42/43 with 100 lows and 120 highs and roots
(8,33,45). In each candidate the smallest root has multiplicity
three. Let its Gram matrix be (B=sE_a), where (E_a) is the
orthogonal projector. In degree-26/27 take (s=560), and in
degree-42/43 take (s=3700), which is four times 925. Thus in
the first case the Gram norms squared are 7 and 9; in the
second they are 33 and 65. Distinct pair products are
(r(w-(d+f-b-c)A-bc/220)), where (w) is the codegree,
(A) indicates adjacency, (d,f) are the degrees, and
(r=1) or (4) respectively. In particular all products are
integers; the second case has residue (-27) modulo 4.
The most permissive lower bound comes from (w=0) and an edge,
because (d+f) is at least (b+c) in both cases.

## Gram basis census

Write B as a Gram of vectors spanning three dimensions. The frame
operator is (sI), and the vector sum is zero. In the first case
choose a maximum-volume basis of three among all vertices. The
squared volume is at least (s^3/\binom{220}{3}) by Cauchy–Binet.
In the second case choose the maximum-volume basis among highs.
The lows' frame contribution is positive semidefinite with trace
3300, strictly below s. The determinant of the high frame operator
is at least (s^2(s-3300)): expand the product of the three factors
(1-\lambda_i/s), or use that their product is at least one
minus the sum of the (lambda_i/s). So highs span and
the chosen squared volume is at least (s^2(s-3300)/\binom{120}{3}).
The corresponding integer minima are 101 and 19,499.

The C++ census lists every basis Gram matrix (G) within these
bounds, with off-diagonals in the necessary integer ranges and
positive leading minors. Reordering basis vectors of the same
degree does not affect the problem, so it keeps one ordering.
For a remaining vector, its code (v) consists of its three
products with the basis. Its squared norm must be
(v^{\mathsf T}G^{-1}v). Enumerating the code via integer quadratic
inequalities for prefixes and the quadratic equality at the last
coordinate is exhaustive. Where the maximum-volume basis was
chosen from the vector's class, replacing any basis vector bounds
the absolute values of coefficients (G^{-1}v) by one (by
multilinearity of the determinant). This restriction applies
to both classes in degree-26/27 and only highs in degree-42/43.
Codes identical to same-class basis codes are included once when
the verifier reinstates the basis; their total multiplicities may
still exceed one.

## Integer moments and compatible supports

For each code with multiplicity (m_v), the class populations,
zero vector sum, and frame operator require
$$
\sum_{v\in \mathrm{low}}m_v=N_L,\quad
\sum_{v\in \mathrm{high}}m_v=N_H,\quad
\sum_v m_vv=0,\quad
\sum_v m_v vv^{\mathsf T}=sG.
$$
The Python script asks the weaker necessary question whether the
right-hand side belongs to the integer column lattice. It
uses exact unimodular column gcd elimination, dropping one pivot
at a time if the corresponding target entry is divisible by it.
This rejects all 991 basis cases in degree-42/43, and 1513 of 1516
in degree-26/27.

For each of the three remaining bases, the compatibility graph
has a vertex for each distinct degree/code type. Two types may
coexist only if at least one choice of adjacency yields a valid
integer codegree and meets the Cauchy–Schwarz constraint for each
of the three Laplacian eigenspace projectors. The Gram product
in this test is (v^{\mathsf T}G^{-1}w), divided by the scale r
when calculating the actual codegree. Any support must be a
clique containing the three basis codes; it extends to a maximal
such clique. The script enumerates all maximal supports containing
the basis and applies the same integer-lattice test. It rejects
all 51. Thus neither spectrum can occur. The per-case ledgers
also store hashes of the generated Gram basis and profile census.
