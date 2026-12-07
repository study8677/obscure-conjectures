# Thin ordinary bases and parity at exceptional cost two

## An incidence bound for thin ordinary bases

Use the [ordinary site-pair bound](../2026-12-07-five-spectral-rows-site-intersections/PROOF.md) and the [odd site cap 13](../2026-12-07-order-325-odd-hubs-cap13/PROOF.md). In an all-odd ordinary bipartite base of sides \(a,b\), let \(h\) sites on the \(a\)-side be large (degree at least ten), and let \(U\) be their total degree. Then \(U\ge11h\) and \(U\ge m-9(a-h)\), since all other sites on their side have degree at most nine. Let \(C\) be the number of opposing sites incident to a large site. If these opposing sites have large-site incidences \(k_j\ge1\), then
\[
U-C=\sum_j(k_j-1)\le\sum_j\binom{k_j}{2}\le\binom h2,
\]
because any pair of large sites shares at most one neighbor. Hence \(C\ge U-\binom h2\).

Every \(b\)-side vertex has positive odd degree. Its contribution to the excess \(m-b\) is its degree minus one. Sum these extras first over vertices with at least one large-site neighbor: each is counted at least once in the sum of the extras over the large sites' neighborhoods. For a single large site, those extras count other sites on its own side with multiplicity; the ordinary pair bound makes each of the other \(a-1\) sites occur at most once. Thus the covered vertices supply at most \(h(a-1)\) extras. An uncovered vertex uses only the \(a-h\) nonlarge sites, so its degree has at most the largest odd value at most \(a-h\). In particular, when \(h=2,a=6\), each uncovered vertex supplies at most two extras.

For \(a=6,b=24,m=60\) there must be at least two large sites since one gives at most \(13+5\cdot9=58\) edges. If \(h\ge3\), the cover lower bound \(11h-\binom h2\) exceeds 24. For \(h=2\), \(U\ge60-4\cdot9=24\), so \(C\ge23\); the excess is then at most \(2\cdot5+2(24-23)=12\), less than \(60-24=36\). Hence this profile is not available in either row.

## Rank and parity at exceptional cost two

Use the [second-shell root calculation](../2026-12-07-order-325-exceptional-second-shell/PROOF.md). At cost two, the projected common root belongs to the root system, and its dot-one section consists of ten complementary pairs in E6 and sixteen in E7. In each simply-laced irreducible system all roots are in the same Weyl orbit, so the exact replay fixes the projected common root to be the first simple root. (Equivalently, positive nonsimple roots can be reflected to smaller height until simple, and the connected diagram conjugates the simple roots.) Regenerate its root section as in the earlier proof.

A component selects at most one root in each complementary pair. Starting with a canonical member, switching exactly one of two selected roots to its complement toggles their adjacency, because the two dots sum to one. For fixed used pairs, the replay enumerates switches, tests that each induced high degree is even and at least six, then checks the exact coordinate rank by rational Gaussian elimination. These parity and minimum-degree requirements are necessary in both order-325 rows.

For E6, check all ten pairs and each nine-pair selection obtained by omitting one. No nine-pair choice passes the degree tests, while the 12 full choices that pass all have rank five. Thus a rank-six E6 component at cost two has at most eight highs. For E7 check every 15-pair choice: the 32 switches that pass all have rank six. Thus rank-seven E7 at cost two has at most fourteen or exactly sixteen highs. No claim is made that full order sixteen is feasible.

## Minimum-cost E8 does not have order 26

Use the [odd-order switching calculation for 27 selected pairs](../2026-12-07-order-325-minimum-e8-high-orders/PROOF.md). Any 26 selected pairs can be extended to 27. On those 27 there is a reference orientation with all degrees even, and the previous exact moment replay showed every degree is sixteen (the Gram row sum is eighteen). Delete the added pair. Exactly sixteen of the remaining sites now have odd degree (the neighbors of the deleted site) and ten have even degree. On an even-sized set, switching selected representatives changes the degree parity at every site by the same amount: for a switch vector \(f\), the change at \(i\) is \((26-2)f_i+\sum_j f_j\) modulo two. Thus no switch can make this mixed parity vector all-even. Order 26 is impossible at minimum E8 cost, in both rows. With the previously established exclusions of 27 and [28 exceptional highs](../2026-12-07-order-325-full-minimum-e8-ordinary/PROOF.md), the minimum-cost E8 exceptional cap is at most 25.
