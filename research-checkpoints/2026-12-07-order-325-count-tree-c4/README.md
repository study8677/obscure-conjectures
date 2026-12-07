# Order 325: count-tree exclusion with C₄ and three C₆ components

The mixed profile `1,19,20,21,23,23,23` is excluded by a 1,519-node
exact integer count tree. It uses the
[same premises and rules](../2026-12-07-order-325-count-tree-extra/README.md)
as the preceding count trees, with 759 covering splits and 760 leaves:
573 rational dual, 46 row-lattice, and 141 orthogonal Gram obstructions.
This leaves ten profiles in this mixed component family only.

    python3 scripts/check.py

Run in a checkout of the progress branch. The standard-library verifier
checks the advertised hashes, decodes the numbered base64/zlib JSON chunks
and replays the exact tree.
