# Order 187: full E8 components excluded

This extends the preceding checkpoint, which reduced a full E8 high
component to 24 vertices. None of the 5,760 possible orientations at
that size satisfies the exact integer neighbor constraints, so no
high component can generate the full E8 lattice. The order-187
spectrum is still open: ordinary line graphs and exceptional E6/E7
remain possible. See [the argument](ORDER_187_NO_FULL_E8.md).

Run `bash replay.sh` with Bash, a C++20 compiler and Python 3. It
regenerates the candidate masks, checks their SHA-256, and verifies
integer projection multiplicities. It replays the finite part of
the proof only; the analytic reduction to these masks is in the note.
