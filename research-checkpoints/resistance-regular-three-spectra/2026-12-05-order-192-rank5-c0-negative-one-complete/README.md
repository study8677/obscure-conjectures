# Cut zero and first pairing −1: all 257,645 bases excluded

The [short-dual screen](../2026-12-05-order-192-rank5-c0-negative-one-screen)
leaves 8,495 bases with no low basis row and first pairing −1 in
the last order-192 spectrum. The
[moment counts](../2026-12-05-order-192-rank5-dual-moment-counts),
[fixed-point profile screen](../2026-12-05-order-192-rank5-dual-moment-fixed-point),
[capacity bounds](../2026-12-05-order-192-rank5-dual-moment-capacity) and
[sign-class bound](../2026-12-05-order-192-rank5-dual-sign-class)
reduce this to 2,989. The exact rational lattice-group certificates
here exclude the remaining 2,989, closing this whole partition.
This does not close the whole order-192 spectrum.

Run `bash replay.sh` from a complete checkout. It regenerates
the bases, checks the earlier screening ledgers, and verifies
every attached rational certificate without a numerical solver.
Requires C++17, Python 3, zstd, sha256sum and shell utilities.
