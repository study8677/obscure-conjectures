# Order 187: full E8 high component sizes reduced to 24

This is a partial structural checkpoint for the surviving order-187
rank-eight spectrum. If an exceptional high component generates the
full E8 lattice, it must have exactly 24 vertices, and there is at most
one. The result does not rule out the order-187 graph or components of
types E6/E7 or ordinary line graphs.

See [the proof](ORDER_187_E8_COMPONENTS.md). For the finite checks, run
`python3 verify_e8_187_fixtures.py` and
`python3 verify_e8_odd187.py`. The first checks the explicit root-slice
identities, deletion fixtures and star patterns used in the structural
proof. The second checks every odd-size pair selection for sizes 23
and 25 and exact integer capacity bounds. The independent C++20
enumerator (`e8_odd_slice187.cpp`, run with argument 23 or 25) agrees
and additionally implements a parity test that is not needed for
these two exclusions. The analytic reductions are in the Markdown
proof, not in the executable certificate checks. No Lean or
independent Codex claim is made here.
