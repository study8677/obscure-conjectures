# Structural constraints on the order-198 rank-six spectrum

The spectrum is \(0^1,3^6,11^{54},18^{137}\) with degrees
15 (90 low vertices) and 16 (108 high vertices).
The integer projector frame
\[
 B=(L-11I)(L-18I)-J=120E_3
\]
has squared norms 2 and 5, and its off-diagonal codegree relation is
\[
 |N(u)\cap N(v)|=B_{uv}+1+(d_u+d_v-29)A_{uv}.
\]
In particular a dot below \(-1\) forces adjacency.

The eigenvalues give
\((L-3I)(L-11I)(L-18I)=-3J\). Modulo 2 this gives \(L^3+L=J\).
For a symmetric matrix its cubic diagonal is \(L\operatorname{diag}(L)\)
over \(\mathbb F_2\), since the off-diagonal terms in each
quadratic form cancel. Its diagonal vector is the low-class
indicator. The diagonal of \(L^3+L=J\) then says that every
vertex has an odd number of low neighbors. In particular a
high vertex has an odd positive low-neighbor count \(k\).

At a high vertex the exact deficit from norm 5 at each edge
is \(3\cdot5=15\). Distinct high profiles cost at least 1;
mixed edges cost at least 2 by the integral bound
\(\lfloor\sqrt{10}\rfloor=3\). If \(t\) counts same-profile
neighbors, the deficit is at least \(16+k-t\). Thus
\(t\ge k+1\ge2\) and every high type has at least three
members. A high–high product below \(-1\) would force all
edges between the two types, at cost at least \(3\cdot7>15\).
For a mixed product below \(-1\), the forced edge costs at
least 7 at the high endpoint, five more than the basic
mixed-edge bound. This gives \(t\ge k+6\ge7\). The low
endpoint would therefore pay at least \(8\cdot4\) across
that high type and recover at most seven from its other
edges, a loss of at least 25 versus its deficit budget 6.
So all high-involving products are at least \(-1\).

Suppose two low vectors had product \(-2\). They would
be antipodal by equality in Cauchy–Schwarz. Products of
a high vector with these two types are opposite integers
and both at least \(-1\), so both are at most 1. For a
vertex of either low type, its forced edge to an antipode
costs 4 of a budget of 6, and all other distinct-profile
edges cost at least 1. It would need at least 12
same-profile neighbors out of its 15. Both low types would
therefore contain at least 13 vertices, all joined across
types, which exceeds the deficit budget. Hence **all**
off-diagonal products are at least \(-1\).

Finally, no edge with product \(-1\) can involve a high
endpoint \(u\). If another endpoint \(v\) is adjacent to
\(u\), it must also be adjacent to every same-type
neighbor of \(u\), since a nonedge at product \(-1\)
would have zero common neighbors. When \(v\) is high
this requires at least three edges of deficit 6, already
more than its budget. When \(v\) is low, the high endpoint
pays four above the basic mixed-edge deficit bound,
so \(t\ge k+5\ge6\). The low endpoint is forced to pay
for at least seven edges of deficit 3 and can recover
at most eight elsewhere; the resulting loss 13 exceeds
budget 6. Thus such a pair has distance three, with exactly
three length-three walks by the off-diagonal polynomial
relation for \(L^3\).

For basis enumeration the expected number of low rows
in the normalized Gram determinant sum is \(90\cdot2/120\).
At least \(1-180/(2\cdot120)=1/4\) of that sum comes from
bases with at most one low row by Markov's inequality.
The total determinant sum is \(120^6\); division by the
number of eligible bases gives the integer cutoff 63.
These are necessary restrictions, not yet an exclusion.
