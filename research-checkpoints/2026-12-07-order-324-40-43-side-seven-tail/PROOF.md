# The large-s size-seven tail is impossible in the degree-40/43 row

This row has 230 highs, 94 lows, and positive frame rank 81 with least positive eigenvalue nine. Suppose a large ordinary bipartite base has smaller side seven and larger side s≥68. Its order v=s+7≤82 gives s≤75. Its normalized cost is 7s/v, so the remaining P norm squared is D=36/5−7s/v<6/7. Each outside high component costs at least m/(m+1) if it has m vertices. There is therefore at most one outside component, and it has order at most five. Hence the host contains at least 225 highs, more than 2s+5, and at least two sites on the larger side have base degree at least three.

By the [unit-gauge argument](../2026-12-07-order-324-40-43-host-side-seven/PROOF.md), v≥75 allows at most five marks per low, all of magnitude one. If A and B' are its signed sums on the two sides (larger first), and m the number of its marks, its dot with P gives the necessary inequality
`[1−(7A+sB')/v]²≤D[5−m+(A−B')²/v]`
by Cauchy–Schwarz on the residual projection. If a site on the larger side of degree at least three were marked negatively, it would require three positive opposite marks. The only possible types in the five-mark cap are (−1,3,4), (−2,3,5), (−1,4,5), (0,3,5): a spare negative opposite mark without any positive mark on the larger side is impossible. All types fail the low-dot inequality for every 68≤s≤75. Hence the two sites are safe from negative marks, and a contrast gives common weighted larger-side degree k≥9, as in the linked argument.

The same low-dot inequality forbids a low with A≥5, since that would require the type (5,0,5). Thus the total signed larger-side marks are at most 4·94=376, whereas the weighted degree equation requires sk−N≥9·68−230=382. This contradiction proves the stated tail exclusion.

## Necessary conditions at s=68

The same count forces at least one low of type (5,0,5) here as well. Denote that low by ℓ. Now v=75 and D=64/75, with equality in its low-dot inequality. Its residual vector is therefore (5/8) times the residual of P, since its residual dot is 8/15. Any outside high is orthogonal to the host and has dot one with residual P, so would have dot 5/8 with ℓ, not an adjacency bit. Thus all 230 highs belong to the host.

For any low j, its projected dot with ℓ is an integer (the raw mark dot) minus 5(A−B')/75, and its residual dot with ℓ is (5/8)[1−(7A+68B')/75]. Their sum is the raw integer plus (5−A−4B')/8. The full dot is always integral, also for j=ℓ, so A+4B'≡5 (mod 8). Enumerating the types with at most five marks that meet both the congruence and the low-dot bound gives (−3,0,3), (−3,2,5), (1,1,2), (1,1,4), (5,0,5). The first type is impossible since a negative larger-side mark needs a positive opposite mark; that type has three negative marks and no positives.

Let x count (5,0,5), y count the two A=B'=1 types together, and z count (−3,2,5). Then x+y+z=94. The sum of all low residual dots with P is 45D, since the highs have zero residual. The types contributing ±8/15 give (8/15)(x−z)=45D, so x−z=72. It follows that y+2z=22, which is the signed smaller-side mark sum 7(45−k)−230. Hence k=9, and x≥72. These are necessary conditions at s=68, not a closure of that profile.
