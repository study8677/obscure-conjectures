# Structural-first exact census at cut 1964

Partial result. Of 1,494,593,245 eligible moment pairs, 1,046,420,322 are excluded by structure **before** the lattice test. Among the rest, 44,131 survive the lattice test and 44,131 also survive the degree-type edge bounds. The cut itself is not excluded here.

Run `./replay.sh` with a C++17 compiler and Python 3.10+. It verifies the cut-specific packing, regenerates the census and independently checks each surviving row with Python integer arithmetic. Pass an existing plaintext ledger as the optional argument to skip census generation. See the [proof](PROOF.md).
