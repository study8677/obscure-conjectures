# Order 320, 36/37 least root two: first 879 minus-six basis cases excluded

Consider the remaining degree-36/37 row with roots \(2,32,40\), least-root rank five, and 290 highs. The integral projector Gram \(P=(L-32I)(L-40I)-4J\) has low/high diagonals 16 and 18, \(P\mathbf1=0\), and \(P^2=1140P\). The high-class trace \(290\cdot18=5220>4\cdot1140\), so an all-high basis exists. Use a maximum-volume all-high basis. As in the [earlier tight-frame calculation](../2026-12-06-order-304-three-small-rank/PROOF.md), high frame eigenvalues lie in \([0,1140]\), and fixing the trace bounds its determinant below by \(1140^4(5220-4\cdot1140)\). Cauchy–Binet gives basis determinant at least
\[
\left\lceil 1140^4(5220-4\cdot1140)\big/\binom{290}{5}\right\rceil=67517 .
\]
Replacement by another high gives the coordinate bound one. The integral lattice squareclass argument and all-three-projector Cauchy bounds are as in the cited tight-frame framework.

Take canonical all-high Grams whose first off-diagonal entry is \(-6\), and consider the first 879 emitted bases in the included deterministic generation order. The exact scalar and modular tests, as in the [degree-36/37 least-root-four exclusion](../2026-12-06-order-320-36-37-a4-closed/PROOF.md), leave 512 raw basis IDs from that prefix. An independently checked integer separating form or covering case tree excludes each of the 512. The checker reconstructs pair modes from all three spectral projectors, the count, row-sum and second-moment equations, and marked-neighbor equations and multiplicity bounds if used. No numerical optimizer participates in replay.

The entire prefix has no unresolved basis. Later minus-six cases, other first-entry values and the overall spectrum remain open.
