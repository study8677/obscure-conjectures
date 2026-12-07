# Order 325: exact integer bounds on type counts

This checkpoint tightens the counts of low vertex types in the 20
remaining profiles of the mixed component family. It proves 29 lower
bounds and 657 upper bounds. No entire profile is excluded here.

Each exact certificate contradicts the complementary integer range:
to prove n≥L, test n≤L−1; to prove n≤U, test n≥U+1. Previously
verified bounds are available to subsequent tests in the serialized order.
The verifier reconstructs every necessary active row and replays
682 rational dual and four bound-propagation certificates. See the
[prior row-lattice argument](../2026-12-07-order-325-common-high-incidence-exclusion/PROOF.md)
and [orthogonal-block bounds](../2026-12-07-order-325-orthogonal-block-gram/PROOF.md)
for the premises.

    python3 scripts/check.py

Run in a checkout of the progress branch. Replay is standard-library
only; it checks the manifest hashes and decodes the numbered
base64/zlib chunks before validating all exact bounds.
