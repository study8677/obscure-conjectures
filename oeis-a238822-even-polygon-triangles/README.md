# Equilateral triangles in a regular polygon: even parameters of OEIS A238822

For every positive even integer (n), let (a(n)) count the nondegenerate equilateral triangles whose three closed sides are each contained in a side or diagonal of the regular (3n)-gon. The triangles are counted by their vertex sets; rotations and reflections of the polygon do not identify different vertex sets. Then
[
a(n)=rac n2left((n+1)^3-9n+5-12,mathbf{1}_{5mid n}ight).
]

This is the **even-parameter formula** for the objects in [OEIS A238822](https://oeis.org/A238822). It is not a claim to have solved the odd conjecture listed there. See [the proof](PROOF.md) and [source and prior-art notes](SOURCES.md).

## Formal verification

The main statement is [`A238822.EvenPolygonCount.exact_number_even`](lean/EvenPolygonCount.lean). It produces a list of genuine closed-chord triangles, proves that each triangle occurs up to permutation of its vertices and no two list entries are the same up to permutation, and proves the exact length. The underlying ordered regular phase exists in the Cauchy completion of the rationals by [`GeometryCodeBridge.concrete_phase`](lean/GeometryCodeBridge.lean). Whole-side containment is equivalent to membership of both endpoints by [closed-segment convexity](foundation/SupportGeometry.lean). Diameter chords are included. The [code specification](lean/TriangleCodes.lean) and [geometric recovery](lean/PolygonTriangles.lean) connect the arithmetic filter to the original objects.

The package is self-contained within this directory. The [foundation](foundation/) contains reusable pure Lean files from the same repository's [A401089 package](../oeis-a401089-pentagons-in-5n-gon/README.md). The pinned toolchain is Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The archived clean build checked 67 modules including the audit driver and recursively checked 3,851 declarations in its 66 imported project modules. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. There is no Mathlib dependency or native proof evaluation.

## Reproduce

From this directory, with Lean 4.36.0 and Python 3.10 or later:

```sh
sha256sum -c certificates/SHA256SUMS
bash scripts/verify_lean.sh                  # or set LEAN_BIN to the pinned binary
python3 -m pip install -r scripts/requirements.txt
python3 scripts/check_even_triangles.py --through 64
python3 scripts/check_segments.py --through 16
python3 scripts/make_finite_root_data.py
curl -fsSL https://oeis.org/A238822/b238822.txt -o /tmp/b238822.txt
python3 scripts/check_oeis_table.py /tmp/b238822.txt
```

- [Exact cyclotomic replay](certificates/exact_even_2_through_64.txt): for each positive even (n) through 64 and both common parities, counts admissible radius triples and tests their concurrence by exact integer polynomial residues. The reported categories are the half-turn, third-turn, overlap and exceptional types observed among the zero sums. No floating-point operations are used.
- [Endpoint geometry replay](certificates/segment_replay_2_through_16.txt): for the eight positive even (n) through 16, generates actual polygon chords and uses numeric segment intersection, nonzero area and equal lengths. Verifies that the counts agree at two tolerances and match the exact checker. This is a numerical cross-check, not a second general proof.
- [Finite-root replay](certificates/finite-roots-6-30.txt): independently computes packed exact cyclotomic coefficients at orders 6 and 30; checks every ordered pair for opposite cancellation, every ordered triple for cube-orbit cancellation, and every ordered three-pair conjugation pattern for each of two shifts. It is separate from the Lean implementation of the finite tables.
- [Published data comparison](certificates/oeis-even-2-through-100.txt): all 50 positive even parameters in the current 100-row OEIS b-file agree with the formula. This is a comparison with tabulated values, not an independent enumeration through 100. [Source hashes](certificates/source-sha256.txt) identify the b-file and Howroyd's PARI source consulted; they are not part of the code distribution.
- [Lean clean-build and recursive audit transcript](certificates/lean-cold-audit.txt).

**Independent Codex CLI review: pending.** This is an unreleased result, not part of v1.3.0 or its Zenodo archive. See [review status](REVIEW_STATUS.md).
