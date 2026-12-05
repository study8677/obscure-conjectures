# Lean 4 check of the sign-class degree arithmetic

This checks the arithmetic behind the [sign-class screen](../2026-12-05-order-192-rank5-dual-sign-class).
The Lean file proves that the sum of degrees at distinct
right endpoints is bounded by the number of edges. It then
combines that counting result with explicit neighbor-degree
assumptions to prove the product bound. It proves
(a(t+2-a)ge 14(t-12)) in the required range, the induced
lower bound when there are at most four low sign-class vertices,
the rounded lower bound on their number, and a narrow-range
endpoint constraint for the base degree.

The equivalence between high induced subgraphs and bipartite
line graphs, the spectral premises and the larger spectrum
proof are **not** formalized here. The abstract edge-list
counting lemma and the arithmetic are separate from those premises.

Run `bash replay.sh` with Lean 4.36.0 and Python 3. Set `LEAN`
to an absolute path if needed. The file has no Mathlib dependency,
compiles with warnings treated as errors, and recursively audits
all local declarations against the three standard permitted
axioms. The independent script exhausts the relevant finite
degree pairs and rounded bounds for counts through 192, and checks 1,000
deterministic endpoint-count fixtures.
