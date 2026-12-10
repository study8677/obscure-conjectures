# Certificates and exact replay

- `SHA256SUMS` binds the Lean source closure, toolchain pin, verification scripts, proof, and source crosswalk.
- `EXACT_FIXTURES.txt` is the expected transcript of `bash scripts/verify_fixtures.sh`. Each script uses standard-library exact arithmetic.
- `lean/AuditSeventh.lean` (relative to the project root) recursively checks every declaration belonging to this project closure, including imported project declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. It rejects local axiom declarations directly. The build also screens forbidden source tokens outside comments and strings and treats Lean warnings as errors.

The five fixture checks cover these finite scopes, separately from the proof:

1. `check_large_shapes.py` enumerates unordered subsets of five and six nonzero integer vectors in $[-2,2]^3$ with mutually nonpositive dot products. Components use the strictly negative dot graph, with ranks determined by exact minors. This is not a census of all real directions.
2. `check_stereographic_upper.py` uses $k\in\{3,4,7,13\}$, gap 7, three integer shell parameters per $k$, and three rational scales per shell. It checks exact unit norms, all score bounds, and the surviving ordered pair count.
3. `check_two_pair_singleton_route.py` tests 900 constructed rational one-dimensional score arrays with 10 comparisons apiece, divided evenly between bounded and each choice of diverging pair. It tests relative-score inequalities and signs for those arrays, not realizability of general physical frames.
4. `check_divergent_pair_singleton.py` replays 750 rational moving-frame fixtures for the correction and cross-score identities. It uses exact projection via a rational linear solve, not the Lean code, and does not establish the asymptotic rate bounds in general.

5. `verify_seventh_regular_frame.py` checks 1,400 synthetic 3-by-3 rational Gram solves and one-sided normalization inequalities, not convergence for arbitrary physical configurations.

- `LEAN_CLEAN_BUILD.txt` records the clean compile and recursive audit.
