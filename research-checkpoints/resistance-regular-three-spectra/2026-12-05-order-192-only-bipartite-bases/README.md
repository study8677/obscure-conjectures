# Both degree-21/22 spectra now require bipartite line-graph bases

In the last two order-192 spectra, every high-induced connected
component must be the line graph of an ordinary bipartite graph.
This removes the last nonbipartite order (12) from the
[preceding reductions](../2026-12-05-order-192-nonbipartite-order11).
It does not exclude either spectrum. Run `python3 scripts/replay.py`
to check the [exact arithmetic certificate](certificates/frobenius.json).

## Coordinate identities at the last nonbipartite order

Assume a nonbipartite base of order 12 and m edges. Use H=24I−L
as before, with frame S and compressed matrix M=24P, where P
projects onto the 4-eigenspace in the frame space. Then
2M=4S−32I−2J in the base coordinates. The matrix 2M is positive
semidefinite of rank at most five.

Each projected low row has integral or strictly half-integral
coordinates and squared norm at most three. At least one half row
is required by the previous rank proof. Every half projection
has entries ±1/2 and exhausts the norm budget, so it has no residual.
Its pairing with w forces eight plus and four minus signs (the
base-coordinate projection of w is all entries 1/2).
Let T be the number of half rows; T is even because the full
coordinate sum is 12. Let b_i count their minus signs at i and c
count unordered pairs of half rows whose negative sets intersect
in two positions. Their full mutual dots are 0 or 1, so the
negative-set intersections have size one or two.

Every integral projection is nonnegative, since each base degree
is at least three and the squared norm is at most three. A projection
with odd support would pair half-integrally with a full-norm half row.
Hence a nonzero integral projection selects exactly two positions.
A pair of selected positions occurs at most twice by the antipodal
residual argument. It cannot be a base edge, and it cannot have
two minus signs in any chosen half row, since then its dot with that
full-norm row would be negative.

## A global trace-square bound

Write A for base adjacency and X_ij for A_ij plus the multiplicity
of the integral pair at i,j, for i≠j. Thus X_ij∈{0,1,2};
a base edge has value 1. If X_ij is nonzero, the endpoints
never have simultaneous minus signs in any half row.

By the coordinate sum 12 the row sums of X are
(d_X(i)=12-T/2+b_i). In particular
(sum_{i<j}X_{ij}=72-T) and
(sum_{i<j}X_{ij}^2le 2(72-T)-m).
The diagonal of 2M is (14-T+4b_i), giving trace (168+4T).

Let (Q=sum_s s s^T), where each s is the sign vector of one
half row; (sum_i s_i=4). The off-diagonal entry of 2M is
(f_{ij}+4X_{ij}), where (f_{ij}=Q_{ij}-2).
Counting sign intersections gives
(sum_i b_i^2=T^2+3T+2c) and
(|Q-2J|_F^2=80T+32c+576).
On a pair with nonzero X, (f_{ij}=T-2-2(b_i+b_j));
therefore
(sum_{i<j} f_{ij}X_{ij}=(T-2)(72-T)-2sum_i b_i d_X(i)).

Expanding the squared diagonal and off-diagonal sums, and using
the bound on (sum X_{ij}^2), all c terms cancel and we get
[
  operatorname{tr}((2M)^2)le5184-224T-32m.
]
But the rank-5 Cauchy–Schwarz inequality would require
((168+4T)^2le5(5184-224T-32m)). Their difference is
(2304+2464T+16T^2+160m>0). This contradiction excludes order 12,
and hence every nonbipartite base in the two spectra.
