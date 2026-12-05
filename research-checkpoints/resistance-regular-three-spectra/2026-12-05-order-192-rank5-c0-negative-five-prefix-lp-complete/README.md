# Cut 0, first pairing -5: 2,208 exact rational certificates

Each row identifies one of the first 30,000 retained rows
of this partition by its original generator index. These exact
rational certificates supply separate exclusions beyond the
integer screening ledgers. This is not the complete partition.

Run `bash replay.sh` from a complete checkout. It deterministically
regenerates the bounded prefix, matches the indexed rows, and
verifies each certificate with the pure-Python integer arithmetic
checker. It does not run a numerical solver.

Together with the [first certificate batch](../2026-12-05-order-192-rank5-c0-negative-five-prefix-lp-first)
and [four exact prefix screen ledgers](../2026-12-05-order-192-rank5-c0-negative-five-prefix-screens),
these records exclude every one of the first 30,000 initial-screen
survivors. They do not cover later rows.
