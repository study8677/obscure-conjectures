# Sharper Gram pairs for the remaining order-144 spectrum

Continue with the rank-five frame and row multiplicity
from the [first slice proof](../2026-12-05-order-144-rank-five-first-slice/PROOF.md).
For a vertex \(v\) of squared frame norm \(q_v\), the
eigenvalue 2 implies the exact deficit identity
\[
 \sum_{j\sim v}(q_v-B_{vj})=2q_v.
\]
All summands are nonnegative: a high–high product is at
most 13; a low–low product is at most 9; a mixed product
is odd and at most 9 by Cauchy–Schwarz. For any distinct
vertices \(u,v\) the common-neighbor count is
\[
 |N(u)\cap N(v)|=(B_{uv}+3)/2+(d_u+d_v-30)A_{uv}.
\]

Suppose a mixed or high–high product is smaller than \(-3\).
Fix one high endpoint. Every vertex with its same high profile
has this product with the other endpoint. Each of the at least
five such high vertices must be a neighbor of that endpoint;
a nonedge would have negative common-neighbor count.
For the other endpoint, each of these neighbors costs at
least \(q_v+5\) from the deficit budget \(2q_v\).
This is impossible for both \(q_v=9\) and \(q_v=13\).
The low–low lower bound was already \(-3\). Thus **all**
off-diagonal Gram products are at least \(-3\).

There can be no edge with product \(-3\) and a high
endpoint \(u\). To see this, write \(k\ge1\) for the low
neighbors and \(t\) for the same-profile neighbors of \(u\).
The bounds on the remaining neighbor products give
\(182\le 176-2k+2t\), hence \(t\ge k+3\ge4\).
If \(uv\) were such an edge and \(u'\) a same-profile
neighbor of \(u\), then \(B_{vu'}=-3\). A nonedge \(vu'\)
would have zero common neighbors, but \(u\) is common.
So \(v\) would have at least five neighbors with product
\(-3\), each costing \(q_v+3\) from its budget \(2q_v\).
Again this is impossible. Accordingly a pair of product
\(-3\) with a high endpoint has graph distance at least 3.

These exclusions apply to all bases, not only to the previously
enumerated slice. For zero low basis rows the partitions with
first pairing \(-7,-5\) disappear, and for one low basis row
the partition with first pairing \(-5\) disappears. All later
pairings below \(-3\) are removed as well. The remaining
rank-five spectrum is not excluded by this lemma alone.
