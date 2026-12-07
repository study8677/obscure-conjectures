# Norm-four E8 high sections have at most 26 roots

Consider a genuine E8 high component whose common projection
P has squared norm four. The high components use the
[unit-pairing representation](../2026-12-07-order-325-balanced-trace-budget/PROOF.md).
We use the standard E8 coordinates, doubled so that a root
is a vector of two nonzero entries ±2, or eight entries ±1
with an even number of negative signs. An actual inner
product is the doubled-vector dot divided by four.

Since the high roots generate the E8 root lattice, P pairs
integrally with every root. Pairing against e_i+e_j and
e_i−e_j in the undoubled model shows that z=2P has
integer coordinates of the same parity. Pairing with the
all-positive half-root gives sum(z)≡0 mod 4. Its squared
doubled norm is sixteen, so it has one entry ±4, four entries
±2, or one entry ±3 and seven entries ±1, always with the
sum condition. The script enumerates all 2,160 vectors.
Reflections in doubled roots act by z↦z−(z·r/4)r. The
exact orbit traversal from (4,0,…,0) contains all 2,160
vectors. Thus we may use that representative for 2P.

The roots pairing to one with P then have first doubled
coordinate one. There are 64 roots, indexed by the seven
remaining sign bits with even parity. Two such roots
have negative dot exactly when their sign bits differ in
six positions. A valid set of highs contains no negative
pair; it is independent in this Cayley graph on the
even-parity subspace of seven binary coordinates.

The graph is seven-regular, with steps e equal to the
all-ones vector except at one position. For any mask w,
the character chi_w(x)=(-1)^(w·x) is an eigenvector.
Complementary w give the same character on even masks,
so weights 0,1,2,3 give one representative for each
of the 64 characters. Orthogonality follows by pairing
x with x+a when the difference of the characters is
nontrivial; the script verifies it exactly as well.
For weight k the eigenvalue is the sum of chi_w(e)
over the seven steps, namely (-1)^k(7−2k). The smallest
eigenvalue is −5.

Let f be the indicator of an independent set of size m
and set g=f−(m/64)1. For the adjacency operator A we have
0=<f,Af>=7m²/64+<g,Ag>. By expanding g into the character
basis, the latter term is at least −5||g||². Since
||g||²=m−m²/64, this gives 12m²/64≤5m and hence m≤26.
No parity or minimum degree bound on the induced high
graph was needed. This rules out any 33-high component
of this specified class but does not resolve a spectral row.
