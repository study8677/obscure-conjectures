# Cut zero and first pairing zero: all 120,680 bases excluded

For the last order-192 spectrum, this closes the entire generator
partition with no low basis row and first pairing 0.
The exact short-dual screen excludes 117,888. The
[first exact checkpoint](../2026-12-05-order-192-rank5-c0-zero-lp-first)
checked 830 and the [second](../2026-12-05-order-192-rank5-c0-zero-lp-second)
checked 750. This checkpoint excludes the remaining 1,212.

Run `bash replay.sh` from a complete checkout. It regenerates
the bases, reruns the short-dual screen and checks the 2,792 rational
certificates from all three exact checkpoints without a numerical solver.
Requires C++17, Python 3, zstd, tar, sha256sum and standard utilities.
The result covers this generator partition only.
