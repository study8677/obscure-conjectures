# OEIS A359009: an odd-order witness at 1,155

The regular 1,155-gon has **at least 2,310 bounded digons** in the full diameter-circle arrangement. A single face has bounding diameter labels `(0,22)` and `(214,1153)`; its rotations and reflections are distinct. This is neither a first counterexample to the odd-order assertion nor an exact count at 1,155.

- [Mathematical proof](PROOF.md)
- [Independent integer replay](scripts/verify_certificate.py)
- [Exact certificates](certificates/)

From this directory, run `python3 scripts/verify_certificate.py`. It verifies the generator bracket and primitive order, all coordinate refinements, the closed cap, the absence of all 666,433 other carriers and all marked original vertices, and the 2,310 distinct ordered boundary-label pairs. The bounded-face and edge conclusions follow as detailed in the proof. It does not test orders other than 1,155.

Independent Codex CLI review: **pending**.

The end-to-end Lean result is `N1155.exists_list_of_2310_distinct_bounded_digons_1155` in [N1155FaceList.lean](lean/N1155FaceList.lean). Each listed face is defined by connected components in the complement of **all** chord carriers. Its edges are connected components of regular points on those carriers, with marked vertices and intersections excluded. The result is stated in a conjugation/rotation-compatible affine chart of the same arrangement, which does not change the face or edge count.

Compile the standalone Lean 4.36.0 source closure and run the complete recursive axiom audit with `python3 scripts/verify_lean.py` (or set `LEAN_BIN` to the pinned binary). The verifier makes a fresh object directory, uses no Mathlib, passes `-DwarningAsError=true`, checks the source fingerprints, and rejects file-level custom axioms and any non-whitelisted transitive axiom. The only allowed standard axioms are `propext`, `Classical.choice`, and `Quot.sound`.
