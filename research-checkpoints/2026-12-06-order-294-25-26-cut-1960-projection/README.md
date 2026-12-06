# Exact projection-count screening at mixed cut 1960

Partial result. The [proof](PROOF.md) derives 45 relaxed low-neighbor profiles for the deferred high-component layouts. Fourteen reusable integer certificates exclude 12,384 of the first census's 14,550 candidate histograms, leaving 2,166. The cut itself remains unresolved here.

Run `./replay.sh` with Python 3.10+, gzip and a C++17 compiler to rebuild the exact input census and verify the forms and residual ledger. To skip rebuilding the census, pass its existing plaintext ledger.
