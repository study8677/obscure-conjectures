# Closing the last Gram basis of the order-300 degree-47/48 spectrum

The [previous exact grid checkpoint](../2026-12-06-order-300-degree-47-48-integer-grid/PROOF.md) excludes 1,060 of the 1,061 possible maximum-volume Gram bases for the spectrum with degrees 47 and 48, roots \(10,36,50\) of multiplicities \(3,47,249\), and 72 highs. The last basis is ID 954. Replaying the same C++ census identifies it with Gram matrix
\[
 \begin{pmatrix}8&4&-6\\4&8&-6\\-6&-6&18\end{pmatrix},
 \qquad \det=576.
\]
Here the type is the degree together with the least-positive-eigenspace-projector coordinates against the three basis vertices, scaled as in the prior method.

The earlier replay knows the three basis vertices are present and enforces their degree and neighbor-coordinate sums. The support branches also establish additional types that must be present. The new verifier uses this information: for each such type choose one actual vertex in that type and impose the same marked-neighbor equations on it. If \(z\) is its coordinate vector and \(d\) its degree, the sum of the coordinate vectors over its neighbors is \((d-10)z\) by \(LP=10P\), where \(P\) is the scaled projector. For this row the coordinate congruence has shift zero. For a type allowed as a neighbor, its number of incidences to the marked vertex is at most its full population, minus one for the mark's own type. If nonadjacency is disallowed the bound is attained. The implementation subtracts original basis and branch-forced occurrences only from the unknown populations, not from the full physical degrees or neighbor-coordinate totals. The neighbor variables for different marks need not be jointly realizable; this is a relaxation, so infeasibility still proves exclusion.

The proof tree covers every support branch. Most leaves have an exact separating form on a real nonnegative system; one more is handled by an empty integer grid. For a remaining grid leaf, the verifier certifies lower and upper integer bounds for every population with exact forms. It then row-reduces the original population moment equations over the rationals, enumerates **every** integer population tuple in the certified box consistent with those equations, and checks one exact nonnegative separating form for the augmented system with each such tuple fixed. This differs from merely testing whether the base integer grid is empty; the base equations can have integer solutions that fail the extra marked-neighbor equations. Every certified leaf is impossible, so basis 954 is excluded.

Together with the earlier 1,060 exclusions, this spectrum is impossible. The other eleven rows in the [order-300 ledger](../2026-12-06-order-300-residual-roster/PROOF.md) are not covered.
