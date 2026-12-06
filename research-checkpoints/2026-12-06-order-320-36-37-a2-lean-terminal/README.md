# Lean 4 certificate for the terminal arithmetic

This checkpoint formalizes the last integer contradiction in the [analytic spectrum exclusion](../2026-12-06-order-320-36-37-a2-analytic-closed/PROOF.md#4-no-degree-36-vector-can-coexist-with-this-simplex). Explicit six-coordinate hypotheses require the proven lower and upper pairing bounds, zero sum, squared sum at least 320, and a nonnegative coefficient row of sum two giving the value −2v. The theorem `RankFiveSimplex.no_terminal` rules out those simultaneous hypotheses.

Run `bash replay.sh` with Lean 4.36.0 (or set `LEAN_BIN` to that executable). It compiles with warnings as errors and recursively audits all local declarations. Only Lean's bundled modules are used. The graph-to-frame, convex-geometric and simplex-reduction steps are not formalized in this checkpoint.
