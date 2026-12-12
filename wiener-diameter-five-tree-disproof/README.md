# Diameter-five Wiener index: a 16-vertex counterexample

Three length-five spokes from a common apex, with their far ends joined by a triangle give a diameter-five graph with total distance 390. Every diameter-five tree on 16 vertices has total distance at most 388. This refutes only the finite-range assertion stated in [the source](SOURCE_CHECK.md), not the asymptotic Conjecture 1.

- [Self-contained disproof](DISPROOF.md)
- [Lean theorem](Statement.lean): `WienerDiameter.explicit_counterexample`
- [Matching tree at 388](TreeAttainment.lean): `WienerDiameter.TreeAttainment.optimum_tree_witness`
- [Independent checks](scripts/verify.py): BFS, Floyd–Warshall, and 1,664 ordered centered-tree side partitions
- [Witness certificate](certificates/witness.json), [Lean audit](certificates/lean-audit.txt), and [independent review status](codex_review.md)

Run with Lean 4.36.0 and Python 3:
```sh
python3 scripts/verify.py
bash scripts/audit_lean.sh
```
The audit builds from a fresh directory, uses only Lean core and Std, treats warnings as errors, and recursively checks all local declarations.
