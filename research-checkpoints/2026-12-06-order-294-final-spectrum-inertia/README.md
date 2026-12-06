# The final order-294 spectrum is excluded

A cut-independent argument needs ten positive directions in the shifted high block, but the full spectrum allows only nine. See [proof](PROOF.md).

Run `./replay.sh` with Python 3.10+ for exact finite checks of the component-capacity certificate, including the count bound and host direction coefficients. The proof, not the script alone, establishes the spectral and block implications. The classification is an upstream dependency; optionally pass `--with-inventory` to also rerun the full-range inventory's finite replay (requires a full progress-branch checkout, gzip and C++17). This is not a Lean formalization or a full all-orders resolution.
