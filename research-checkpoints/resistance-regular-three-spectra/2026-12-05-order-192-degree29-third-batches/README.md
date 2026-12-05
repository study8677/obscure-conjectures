# Degree 29/30 at order 192: [110,000,160,000) exact basis exclusions

This independently certifies exclusion of 50,000 more retained bases
in the stated zero-based interval of the 300,141-basis exact cap output.
The first three checkpoints now cover [0,20,000) and [40,000,160,000),
for 140,000 retained bases in total. The full spectrum remains open.

Run `bash replay.sh` from the full repository checkout. The replay
regenerates the complete Gram and cap ledger, checks the interval,
and independently verifies every compact certificate without an LP solver.
The exact compact format and proof are in the
[first checkpoint](../2026-12-05-order-192-degree29-first-batches).
