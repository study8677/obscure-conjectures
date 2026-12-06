# Host-wide common-neighbor budgets close order 304

The [earlier exclusion](../2026-12-06-order-304-degree-34-36-exclusion/PROOF.md) leaves one spectrum at order 304: degrees 35/36, Laplacian roots 6/28/38 with multiplicities 6/51/246, and 172 high vertices. By the [bipartite-only reduction](../2026-12-06-order-304-bipartite-only/PROOF.md) there are no exceptional or attached high components, all ordinary bases are bipartite, and their joint double-star ledger applies. The mixed cut is at most floor(38·172·132/304)=2838, so not every high can have at least 17 low neighbors. Since every high has odd mixed degree, there is a high mark of mixed degree at most 15. The existing local ledger leaves exactly two modes for such a mark: k=15 with base endpoint weights (5,18) or (6,17).

Fix one of those modes (A,B). A low neighbor of the mark hits r of its A−1 high neighbors in the first clique and s of its B−1 in the second. By the double-star Gram bound it is necessary that (B+r−s)(A+B−(B+r−s))≤3(A+B), and the mixed edge codegree cap also gives r+s≤21. The new point is to sum codegrees of the mark with the other highs in each clique. For each such high on the A host, at least A−2 of its common neighbors with the mark are already high, and an adjacent high pair has total codegree at most 26. Thus their common lows number at most 26−(A−2). Summing over those A−1 highs gives
```
sum r ≤ (A−1)(28−A).
sum s ≤ (B−1)(28−B).
```
The sum is over the mark's k low neighbors; this is a direct double count of edges between those lows and the corresponding high-neighbor clique.

The exact finite dynamic program forms all reachable aggregate (sum r,sum s) of k admissible local pairs under these two capacities. The one-low triangle count R is the sum of the two aggregate numbers. Since R+2E≤21k and R+E=T−T_H, it must be at least 2(T−T_H)−21k. The exact upper and required lower bounds are respectively 210 and 223 for (5,18), and 218 and 247 for (6,17). Both modes fail. Thus the necessary mark cannot exist, excluding the last spectrum at order 304.
