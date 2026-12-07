# Order 325: additional count tree with two C₅ components

A 41-node exact count tree excludes the mixed component profile
`1,19,19,20,20,22,22`. It uses the same premises and rules as the
[preceding two count trees](../2026-12-07-order-325-count-tree-extra/README.md):
20 covering splits, 19 rational dual leaves, one row-lattice
contradiction and one orthogonal-block Gram obstruction. This leaves
nine profiles in the mixed component family only.

    python3 scripts/check.py

Run in a checkout of the progress branch. The standard-library script
replays the previous certificates, then checks this additional JSON tree.
