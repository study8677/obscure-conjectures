# Order 320, 36/37 least root two: minus-six raw basis cases 8,103–17,194 excluded

Consider the remaining degree-36/37 row with roots \(2,32,40\), least-root rank five, and 290 highs. The integral projector Gram \(P=(L-32I)(L-40I)-4J\) has low/high diagonals 16 and 18, \(P\mathbf1=0\), and \(P^2=1140P\). The high-class trace \(290\cdot18=5220>4\cdot1140\), so an all-high basis exists. Use a maximum-volume all-high basis. As in the [earlier tight-frame calculation](../2026-12-06-order-304-three-small-rank/PROOF.md), high frame eigenvalues lie in \([0,1140]\), and fixing the trace bounds its determinant below by \(1140^4(5220-4\cdot1140)\). Cauchy–Binet gives basis determinant at least
\[
\left\lceil 1140^4(5220-4\cdot1140)\big/\binom{290}{5}\right\rceil=67517 .
\]
Replacement by another high gives the coordinate bound one. The integral lattice squareclass argument and all-three-projector Cauchy bounds are as in the cited tight-frame framework.

Take canonical all-high Grams whose first off-diagonal entry is \(-6\), and consider emitted bases 8,103 through 17,194 in the included deterministic generation order. Raw IDs 1 through 8,102 are covered by the [previous checkpoint](../2026-12-06-order-320-36-37-a2-minus6-prefix8102/PROOF.md). The exact scalar and modular tests, as in the [degree-36/37 least-root-four exclusion](../2026-12-06-order-320-36-37-a4-closed/PROOF.md), leave exactly 4,096 retained bases in this new interval (positions 4,097–8,192 in the retained stream). An independently checked integer separating form or covering case tree excludes each of the 4,096. The checker reconstructs pair modes from all three spectral projectors, the count, row-sum and second-moment equations, and marked-neighbor equations and multiplicity bounds if used. No numerical optimizer participates in replay.

## Analytic exclusion of the upper tail

Independently, a canonical first entry at least 13 is impossible for any all-high maximum-volume basis. All off-diagonal entries would be at least 13 by canonicalization, so the Rayleigh quotient of the ones vector gives largest Gram eigenvalue at least \(18+4\cdot13=70\). The Gram trace is \(5\cdot18=90\). By arithmetic-geometric mean on the four other eigenvalues, the determinant is at most \(\lambda((90-\lambda)/4)^4\) at largest eigenvalue \(\lambda\). This expression decreases for \(\lambda\ge70\), so the determinant is at most \(70\cdot5^4=43750<67517\). 

This excludes the stated interval and reiterates the upper-tail bound. Later minus-six cases, entry values from minus five through twelve, and the overall spectrum remain open.
