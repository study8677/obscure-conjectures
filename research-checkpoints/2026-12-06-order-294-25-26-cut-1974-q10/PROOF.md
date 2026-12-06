# No high with mixed degree fourteen in the q=10 residuals

The [cut-1974 ledger](../2026-12-06-order-294-25-26-cut-1974-transport/PROOF.md) has five q=10 rows, all with 9≤g≤10, b≤1 and h≤13. Here q,g,b count high mixed degrees 20,14,18 respectively.

A genuine exceptional component carrying a k=14 high would appear in the [standard E7 census](../2026-12-06-order-294-25-26-exception-cap19/PROOF.md) with 1≤g_component≤10, b_component≤1 and q_component≤10. No graph survives that finite census even before testing low projections. Thus every k=14 high must be ordinary.

An ordinary 3–5 base edge in a base of at least thirteen axes is impossible under h≤13 by the [large-base proof](../2026-12-06-order-294-25-26-cut-1976-final/PROOF.md), which has no total-q hypothesis. In a smaller odd base containing 3–5, the host types are weights 1,3,5 on the port side and 7,9,11 on the hub side. Weight thirteen is an isolated star. If there are no hubs, a nonempty (3,5)-biregular component has at least fifteen 3–5 edges. In the general case let (x,y,z,p,j,r,s,t) count edges 1–7,1–9,1–11,3–7,3–9,3–11,5–7,3–5 in that order. The six degree sums enforce
`x+y+z=A1`, `p+j+r+t=3A3`, `s+t=5A5`, `x+p+s=7B7`, `y+j=9B9`, `z+r=11B11`.
The capacities are the products of the respective two host populations, since the base is simple. Also p+y≤1, x+t≤10, r≤10, and t≥1. Exhausting nonnegative integer counts satisfying these constraints and the sum of the host populations at most twelve gives none. The replay solves for s,x,z,j,r from the other data and checks every tuple.

After excluding 3–5, the odd base is bipartite, and the [3–11 local argument](../2026-12-06-order-294-25-26-cut-1976-no-k20/PROOF.md) at h≤13 excludes that k=14 type (even with any degree-one ports at other hubs). No weight-twelve or thirteen host is possible, since its incident edges alone would require at least twelve k=14 highs. These are the complete ordinary k=14 possibilities. Thus g must be zero, contradicting g≥9 in every row.
