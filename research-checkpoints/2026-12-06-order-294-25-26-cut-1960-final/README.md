# Cut 1960 is excluded

The [proof](PROOF.md) excludes all 171 degree histograms left by the projection and transport replays. The mixed-cut upper bound for the remaining order-294 spectrum decreases to 1958. Order 294 itself is not excluded.

Run `./replay.sh` with Python 3.10+ from a repository checkout to verify the residual ledger digest and replay the final scope. The preceding checkpoints separately replay the exact integer transport, individual projection, and component certificates.
