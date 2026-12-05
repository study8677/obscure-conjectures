# Cut one and first pairing 1: all 489,283 bases excluded

For the last order-192 spectrum, the earlier
[short-dual checkpoint](../2026-12-05-order-192-rank5-c1-positive-one-screen)
leaves 23,943 candidates. Integer
[moment counts](../2026-12-05-order-192-rank5-dual-moment-counts)
leave 6,270, their
[fixed-point refinement](../2026-12-05-order-192-rank5-dual-moment-fixed-point)
leaves 5,007, and
[capacity tightening](../2026-12-05-order-192-rank5-dual-moment-capacity)
leaves 4,817. Every one of the remaining bases is ruled out by an
attached exact rational lattice-group certificate. This closes the
whole generator partition, not the whole order-192 spectrum.

Run `bash replay.sh` from a complete checkout. It regenerates
all bases, checks each screen and every certificate, and requires
C++17, Python 3, zstd, sha256sum and shell tools. No numerical solver
is needed in replay.
