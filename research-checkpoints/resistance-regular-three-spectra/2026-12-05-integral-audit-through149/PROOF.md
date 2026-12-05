# Exclusion coverage for orders 147–149

The [rank-one projector](../2026-12-05-integral-audit-through135/PROOF.md)
calculation excludes the three positive simple-root rows with
nonsquare rational diagonal ratio: the eigenvector can be
chosen rational, and the ratio of its squared coordinates
is a rational square. Both degree-class diagonals in these
three rows are nonzero. CASES.tsv maps the other 12 integral
rows one-to-one to either a Gram ledger or the orthogonal-pair
argument below.

## Gram frame and basis coverage

For distinguished root \(j\) and other two roots \(a,b\),
let \(F\) clear the denominator of \(ab/n\). The integral frame
\(B=F((L-aI)(L-bI)-(ab/n)J)\) is \(S E_j\),
\(S=F(j-a)(j-b)>0\), in all cases used here. Its squared
norms and class populations follow by substituting the
degrees and using the Laplacian trace. The relation
\(B_{uv}=F(|N(u)\cap N(v)|+(a+b-d_u-d_v)A_{uv}-ab/n)\)
supplies the Gram-product congruence and the degree-pair
lower bounds except where strengthened below.
The determinant square class and bounded basis replacement
are as in the [preceding audit](../2026-12-05-integral-audit-through135/PROOF.md).

The permitted basis class is all vertices for 147Q and 147V;
only low rows for 147R, 147T and 148B; and only high rows for
147S, 147U, 147W, 147X, 148A and 148C. In each restricted
case the trace of the complementary rows is less than \(S\),
so the permitted rows span. If the excluded trace is \(T<S\),
the determinant of the allowed frame operator is at least
\(S^{r-1}(S-T)\): divide by \(S\) and apply
\(\prod_i(1-\mu_i)\ge1-\sum_i\mu_i\) to the complement.
Dividing the Gram determinant sum by the number of eligible
bases then gives the generator's integer determinant floor.

For 147Q and 147S the distinguished root is 1. At a high
vertex the deficit between its squared norm \(q\) per edge
and its total neighbor-product sum is \(q\). Products with
distinct high types are at most \(q-1\), and mixed products
are also at most \(q-1\) by Cauchy–Schwarz and integrality.
Thus high multiplicity is at least \(e-q+1\): 13 for 147Q,
15 for 147S. A negative product cannot be incident to a high
vertex on an edge. A nonedge requires nonnegative codegree,
and a low–low edge gives no smaller lower bound than a
nonedge since \(a+b-2d>0\). This justifies uniform lower
dot floors \(-2\) and \(-4\), respectively.

For 147R, 147V and 147W, \(B=198E_3\) with squared norms
4 and 7. The relation \((L-3I)(L-14I)(L-21I)=-6J\) gives
\(L^3=L\) modulo 2. The diagonal identity
\(\operatorname{diag}(L^3)=L\operatorname{diag}(L)\) modulo 2
shows the number of high neighbors is even at every vertex.
A high vertex therefore has a low neighbor. Its total
neighbor deficit is 21, with each low neighbor costing at
least 2. A high–high dot below \(-2\) forces all edges
between those two types and costs at least 10 each.
Either type having two or more vertices then costs at least
22 at an endpoint, including a low neighbor. Both types
would have to be singleton, but then the remaining 18
neighbors cost at least one each, again impossible.
For a mixed dot below \(-2\), every high vertex of the
type must join that low vertex, costing at least 10 at the
high endpoint. The other neighbors cost at least one each
unless they share its high profile, so the high type has
at least eight vertices. The low endpoint loses at least
7 per forced edge and can gain at most 1 per other edge;
\(8\cdot7-10=46>12\), its deficit budget. Thus the mixed
and high–high floors are \(-2\); the low–low bound is \(-3\).

## The order-147 orthogonal pair

For degrees 17/18 with roots 1,14,21, the distinguished
frame is \(260E_1\), with norms 3 and 4. The low rows have
trace \(68\cdot3<260\), so high rows span rank two.
Every neighbor deficit is nonnegative: the mixed product
is at most 3. A negative product consumes more than the
whole eigenvalue-1 deficit, and so cannot occur on an edge.
The nonedge formula therefore bounds the dot of an
independent high pair by \(-2\le t\le3\). The determinant
\(16-t^2\) has square class supported on the primes of 260;
testing the six integers allows only \(t=0\). In this
orthogonal basis a low row would need integral products
\(k,l\) with \(k^2+l^2=12\). This is impossible.

## Ledger tails

The usual projection and Farkas replays exclude the listed
direct cases. 147R uses a separate exact verifier: only two high vertices
exist, so its unresolved rows branch over the unordered pair
of their admissible profiles, including the repeated type.
Each such branch has an explicit rational contradiction.
The 11,019 bases in 147V leave only eight
for the maximal-compatible-support checker. It enumerates
all support cliques compatible with rank-four basis
replacement, checks archived conditional
exclusions and checks the final exact contradiction on
every remaining support. The four bases in 148A leave one
for the analogous tail: after enumerating maximal supports
and applying conditional drops, four close by exact linear
inequalities and two have rationally unique nonintegral
population solutions. 148B and 148C have no admissible bases.

In 147W, the independent integer checker applies each
capacity-projection certificate to all 343,392 generated
rows, leaving 515. The next ledger excludes 510 by moment
certificates and two by mandatory-basis neighborhood
certificates. The three remaining indices 20, 26 and 275
are all closed by the exact global and conditional ledgers.
The chosen high basis is the lexicographically least
canonical Gram key among maximum-volume high bases.
A one- or two-vector replacement cannot increase volume;
at equality it cannot improve this key. The tie checker
uses exactly those restrictions to build a superset of
possible support, then verifies each pure-integer
conditional deletion or contradiction. This covers all
remaining rows without assuming any numerical search
discovery is a proof.
