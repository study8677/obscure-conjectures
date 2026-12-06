# Cut 1958 is excluded

The [proof](PROOF.md) excludes all 1,027 histograms left by the exact transport replay. The upper bound for the remaining order-294 spectrum drops to 1956. This does not exclude order 294.

From a repository checkout, run `./replay.sh` with Python 3.10+ to verify the residual ledger digest and replay its membership in the excluded scopes. The preceding checkpoints separately replay the integer certificates.
