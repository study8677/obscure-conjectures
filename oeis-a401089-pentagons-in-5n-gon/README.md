# Regular pentagons bounded by the chords of a regular 5n-gon

All four formulas in [OEIS A401089](https://oeis.org/A401089) are proved for positive n. Each side of a counted pentagon lies on a finite side or diagonal segment. The count is of vertex sets, not vertex labels or congruence classes.

| n | Number of pentagons |
|---|---:|
| Odd | n(3n+1)/2 |
| 2 or 4 modulo 6 | 4n² |
| 6 modulo 12 | 4n² + 25n |
| 0 modulo 12 | 4n² + 45n |

- [Proof](PROOF.md): geometric bijection, root-of-unity classification, and complete finite computation at the two reduced orders.
- [Source and scope](SOURCE_CHECK.md): OEIS revision, original attribution, exact interpretation, and related literature.
- [Lean theorem](PentagonCardinality.lean): `a401089_at_phase` proves the count, with no duplicate vertex sets, for any admissibly parametrized outer polygon. `a401089` constructs the ordered unit-circle phase in the rational Cauchy completion for each positive n. `RawInscribed` in [UnlabelledChords.lean](UnlabelledChords.lean) defines the regular pentagon and its closed chord-side condition.
- [Exact source formula](SourceFormula.lean): the four OEIS congruence cases are exhaustive, and the Lean count is rewritten to the original formula in each case.

> **Pending independent Codex CLI review.** See [review status](REVIEW_STATUS.md).

## Clean Lean verification

Install the toolchain named in [lean-toolchain](lean-toolchain) and run the following from this directory. The audit runs each source with warnings treated as errors, builds from a temporary directory without prebuilt project modules, and recurses through the axioms of every local declaration, including private and generated declarations. No Mathlib installation or other Lean package is required. The audit can use up to three independent Lean processes by default; pass `--jobs 1` to run sequentially.

```sh
bash scripts/audit_lean.sh
```

## Independent exact Python verification

Python 3 only. These finite tests independently check the cases listed here, not the universal quantifier of the theorem. The odd and even test drivers share `count_exact.full`; they are not separate independent implementations of that full enumerator.

| Command | Coverage |
|---|---|
| `python3 scripts/count_exact.py` | The two reduced even tables at orders 20 and 60, plus all pentagons for n=1–31, 35, 42, 43, 49, 60, 70, 84, 105. Uses exact integer cyclotomic remainders and adjacent-segment tests. |
| `python3 scripts/check_odd_cardinality.py` | Compares constant-tuple codes with direct sets for odd n=1–119 (433,770 codes), then verifies whole counts for odd n=1–31, 35, 39, 45, 49. |
| `python3 scripts/check_even_partition.py` | 28,000 aligned four-exponent candidates at orders 10 and 30 by uncompressed polynomial division; whole counts for even n=2–30 and 36, 42, 48, 54, 60. |
| `python3 scripts/check_generic_orbit_cardinality.py` | Compares 56,625 code outputs with direct dihedral-orbit enumeration for a=n/2 from 1 to 150. |
| `python3 scripts/check_direct_corners.py` | A second whole-geometry enumerator, for every n from 1 to 12. It tries all 178,380 parity-compatible ordered triples of initial chords and reconstructs the five corners without the support Fourier or mean test. Chord-line checks use exact polynomial remainders; orientation and disk containment use exact rational intervals with outward rounding, and any indeterminate nonzero sign aborts the run. |

Expected outputs and a replay command are in [certificates](certificates/README.md).

### How the second geometric enumerator works

Let $u$ and $wu$ be consecutive outward unit normals, where $w$ is the
primitive fifth root corresponding to a counterclockwise turn. Write $C_a$
and $C_b$ for twice the signed offsets. Subtract the two line equations,
after multiplying them by $wu$ and $u$ respectively, to obtain the
scaled intersection
$$
(w-w^{-1})x=C_a wu-C_b u.
$$
Two such intersections determine the first side vector. Rotate that vector
by successive powers of $w$ to get the other corners. The program checks
the orientation, checks that the fourth and fifth supporting lines actually
have chords of the required parity, and checks that all corners lie in the
closed disk. Each closed chord is its line intersected with the disk; hence
both endpoints, and then the full edge, lie in the required segment.
