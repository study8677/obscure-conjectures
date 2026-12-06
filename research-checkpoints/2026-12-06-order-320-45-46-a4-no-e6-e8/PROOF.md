# Order 320, degrees 45/46 and roots 4/40/48: no E6 or E8 high component

Consider the row with 60 highs (degree 46), low degree 45, positive roots 4, 40, 48 and least-root multiplicity five. Put \(Q=48I-L\) and \(P=(L-40I)(L-48I)-6J\). The high vectors for \(Q\) have squared norm two and lows have squared norm three. In \(P\) the respective squares are 28 and 24. For distinct vertices, \(P\) is codegree minus six, also subtracting \(d_i+d_j-88\) on edges. In particular mixed-edge codegree is at most 34, so \(P\)-pairing to a mixed neighbor is at most 25. By \(LP=4P\), a high has deficit \(4(28)=112\), with each mixed neighbor costing at least three. Expanding the pairing sum over neighbors gives \(2T=1636-k\), where \(k\) is mixed degree. Hence \(k\le36\) is even and the induced high degree is at least ten.

A genuine E8 component is excluded by the usual [integral-center criterion](../2026-12-06-order-320-25-26-ordinary/PROOF.md). It has at most 36 highs by tensor squares. The projection of the full center has squared norm \(0<s<20/3\) since there are 60 highs and the outside component is orthogonal to the projection. E8 self-duality makes the pairings integral, with sum \(48s\) and sum of squares at most \(44s+4s^2/(20/3)<48s\), impossible.

## E6 center and geometry

Every E6 root has at most ten compatible dot-one neighbors, by the same [opposite-pair geometry](../2026-12-06-order-315-39-40-a8-ordinary/PROOF.md). An actual E6 component therefore has induced high degree exactly ten, mixed degree 36, and size \(m\) between eleven and 21 by the symmetric-square dimension bound. Its projected center is the sum of its high roots divided by twelve, pairing by one with each generator, hence in the E6 dual with squared norm \(m/12\). Enumerate a dominant dual vector of square between \(11/12\) and \(21/12\) using the positive inverse Cartan entries. The two possible dominant vectors each have square \(4/3\), so \(m=16\). For each, exactly sixteen roots in the root system pair by one with the center, so the component uses the entire slice. The exact geometry replay checks that each slice is 10-regular and any nonadjacent pair has six common high neighbors.

## Alias classes contradict the complementary projector

A high in this component spends at least \(36\cdot3=108\) of its deficit on mixed neighbors, leaving at most four for its ten high neighbors. Hence at least six high neighbors share its \(P\)-vector; each equality class has at least seven highs. On such a class the positive semidefinite matrix \(8E_{40}=Q-P/36-(48/320)J\) restricts to \(Q-(167/180)J\). An independent triple or an edge and isolated vertex would require dual center square \(3/2\) or \(7/6\), respectively (the inverses of these diagonal or two-block Gram matrices give the stated center squares). Both are incompatible with this subtraction. Therefore, given a nonadjacent pair inside a class, every other member of its class must be adjacent to both; there are at most six such common high neighbors. Since a clique class in dimension six cannot exceed six, every class has size at most eight. Partitioning the sixteen highs gives exactly two classes of size eight.

Each high has at least three adjacent highs in the other class. The shared \(P\)-vectors of the two classes have an integer pairing less than 28, and if it were below 27 those at least three neighbors alone would use six units of deficit. Thus the pairing is 27 and all entries of \(P\) on the component are at least 27. On the vector of ones for the sixteen highs, the complementary projector has quadratic form at most
\[
16\cdot12 - 16^2(27/36+48/320)<0
\]
because \(Q\) has row sum twelve on the component. This is impossible. Hence E6 cannot occur.

E7 and ordinary components are not excluded by this checkpoint, and the spectrum remains open.
