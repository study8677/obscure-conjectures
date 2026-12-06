# Rank-three frame and two-anchor neighborhood refinements

Use the [rank-three Gram basis enumeration and exact population checks](../2026-12-06-order-324-two-rank-three-spectra/PROOF.md), with the [one-anchor equations](../2026-12-06-order-324-three-rank-three-neighborhoods/PROOF.md). The [rank-two joint neighborhood argument](../2026-12-06-orders-324-325-rank-two-closed/PROOF.md) applies to any two actual anchor vertices of a rank-three basis as well. Track two neighbor populations and one common-neighbor population in every type, excluding both anchors. Test both possible anchor edge bits whenever they meet the codegree interval. The two original vector equations \(LW=aW\) are now enforced in all three anchor-product coordinates instead of two. The same exact linear inequalities, degree and common-neighbor counts, triangle intervals, and lower/upper population boxes apply. Fixing the selected pair is sound for each basis because all three basis vertices must exist in any realization.

The proof data cover all Gram bases for the following exact rows.
- Order 324, 44/45, roots 6,36,48, multiplicities 3,71,249, 270 highs: 349 frame-box, one lattice/support, 41 single-anchor, and four two-anchor contradictions.
- Order 324, 51/52, roots 12,38,54, multiplicities 3,42,278, 120 highs: 667 frame-box, 37 lattice/support, 25 single-anchor, and two two-anchor contradictions.
- Order 325, 60/62, roots 3,55,65, multiplicities 3,75,246, 312 highs: 795 frame-box contradictions suffice.

For each two-anchor entry, both admissible edge scenarios must have exact checked integer certificates, as must all occupied basis entries by their indicated method. This rules out the three specified spectra, not all rows with these degree pairs.
