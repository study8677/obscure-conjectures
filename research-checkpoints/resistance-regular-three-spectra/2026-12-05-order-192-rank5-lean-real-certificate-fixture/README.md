# One published order-192 rational certificate replayed in Lean

This takes **actual generator row 1,400** (zero-based in its
second-pairing subpartition) from the
[complete earlier checkpoint](../2026-12-05-order-192-rank5-secondpair-104).
The exact Python extraction recomputes its surviving integral
covering-group support, checks that there is one support and
that its published equality-frame certificate is valid, and
regenerates `FixtureData.lean`. Its 22 equality rows have 45
variables; there are no inequality rows in this fixture.

Lean kernel computation with ordinary `decide` checks the
combined coefficient signs and negative right-hand side.
Using the [linear certificate core](../2026-12-05-order-192-rank5-lean-rational-certificate-core),
it proves that no nonnegative integer assignment solves the
system even after scaling the right-hand side by any positive
integer. Clearing denominators is the mathematical reduction
from a rational assignment to that assertion. The generator,
the covering-group reduction and the rest of order 192 are not
formalized by this one fixture.

Run `bash replay.sh` from a complete checkout with Lean
4.36.0, Python 3, a C++17 compiler, patch, zstd and sha256sum.
It compares regenerated data byte for byte, compiles without
Mathlib, treats warnings as errors and recursively audits the
local declarations in all three Lean files.
