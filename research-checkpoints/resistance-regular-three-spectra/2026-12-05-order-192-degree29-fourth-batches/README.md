# Degree 29/30 at order 192: [160,000,230,000) exact basis exclusions

This independently certifies exclusion of 70,000 more retained bases
in the stated zero-based interval of the exact 300,141-basis cap output.
The first four checkpoints cover [0,20,000) and [40,000,230,000),
for 210,000 retained bases in total. The full spectrum remains open.

Run `bash replay.sh` from the full repository checkout. The replay
regenerates the complete Gram and cap ledger, checks the interval,
and independently verifies the compact certificates without an LP solver.
The exact compact format and its proof are in the
[first checkpoint](../2026-12-05-order-192-degree29-first-batches).
