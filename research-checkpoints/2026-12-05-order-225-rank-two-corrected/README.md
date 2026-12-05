# Corrected verification of three order-225 rank-two exclusions

This supersedes the implementation in the [early rank-two checkpoint](../../2026-12-05-order-225-rank-two/). The earlier verifier used the low degree plus one where the actual high degree was needed, so its claimed exclusions were not justified by that replay. The replacement uses the actual pair throughout and independently certifies all three exclusions. It makes no claim on unrelated order-225 spectra.

Run `bash replay.sh` with a C++17 compiler and Python 3. It regenerates the full determinant-bounded basis sets (6, 12 and 2 bases) and uses exact certificate arithmetic without numerical optimization.
