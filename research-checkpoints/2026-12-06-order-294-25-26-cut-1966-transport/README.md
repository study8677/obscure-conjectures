# Cut 1966: exact transport replay

Partial result. Of 151,306 degree histograms left by the first screen, 148,927 are excluded by integer transport certificates, leaving 2,379. Neither cut 1966 nor order 294 is ruled out by this checkpoint alone.

Run `./replay.sh` with a C++17 compiler, Python 3.10+ and gzip. It reconstructs the exact census unless an existing plaintext ledger is provided, verifies all separators, compares the residual ledger and checks the two targeted lattice cases. See the [proof](PROOF.md).
