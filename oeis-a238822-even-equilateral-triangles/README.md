# A238822: equilateral triangles at every positive even order

For every positive even integer $n$, the number of equilateral triangles whose sides lie on finite sides or diagonal segments of the regular $3n$-gon is

$$
a(n)=\frac{n^4+3n^3-6n^2+6n}{2}-6n\,\mathbf 1_{10\mid n}.
$$

Three vertices determine one triangle, regardless of listing order. The correction removes two extra families of concurrent triples of supporting chords when $10\mid n$. The segments are closed: shared polygon vertices are not excluded.

**Scope and provenance.** [OEIS A238822 revision 32](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A238/A238822.seq) records a conjecture for odd $n$ only; [bdolan02's merged proof](https://github.com/lefttosolve2/open-math-agents/pull/77304) addresses that odd formula. This is the even extension, not a new proof of the originally stated odd conjecture. The displayed data and the linked tabulation are prior numerical work. The human-readable argument uses [Poonen–Rubinstein, Theorem 3 and Table 1](https://arxiv.org/pdf/math/9508209v3); the Lean proof derives its own short-root-sum classification and does not assume that theorem.

- [Proof](PROOF.md)
- [End-to-end Lean theorem](A238822Even.lean): `EquilateralChord.A238822Even.a238822_even` constructs the ordered-circle model and a list of vertex-set predicates, proves its membership characterization and no duplicates, and gives the exact closed form. `literal_segment_equivalence` verifies that endpoint containment gives containment of the whole side.
- [Lean audit transcript](certificates/lean-axioms.txt) and [exact finite replay](certificates/even-through-100.txt). The standalone project includes support and cyclotomic modules reused from the monorepo's A401089 work, so it needs no adjacent directory or Mathlib.

With Lean 4.36.0 and Python 3:

```sh
bash scripts/verify_lean.sh
bash scripts/replay.sh
```

The Lean script compiles every module with warnings promoted to errors; the audit follows every project declaration's dependencies and permits only `propext`, `Classical.choice`, and `Quot.sound`. The Python replay checks the 40 displayed terms against the odd/even formulas, and for each positive even $n\le100$ builds the chords, checks finite segment intersections by endpoint interlacing (including shared endpoints), and tests concurrency by exact integer reduction modulo the cyclotomic polynomial. The finite replay counts the two general degenerate families and the exceptional family separately; it is supplementary, not an all-order proof.

**Publication status:** verified pre-review result. Independent Codex CLI review is pending; no Release or Zenodo version is claimed.
