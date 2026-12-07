# Two or more complete non-star bases cannot coexist with cocktails

[Proof](PROOF.md). This excludes all 635 profiles in order 325,
degree 36/37, that have at least two complete bipartite non-star
bases, at least one cocktail-party component, and otherwise
only complete bipartite bases or ordinary stars.

Run `python3 scripts/check.py` to independently replay every
integer separation witness on the rational low-type model.
In Lean 4.36.0, `lean -DwarningAsError=true Certificate.lean`
checks the scalar frame implication and count only.
This is a component-family result, not a whole-row exclusion.
