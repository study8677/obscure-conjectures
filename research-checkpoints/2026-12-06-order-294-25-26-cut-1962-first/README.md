# Structural-first exact census at cut 1962

Partial result. Of 2,711,348,853 moment-eligible histogram pairs, 1,965,898,559 are excluded by structure before either lattice or edge screening. Of the others, 1,705 survive the lattice test and 1,705 also survive the degree-type edge bounds. This checkpoint alone does not settle cut 1962.

Run `./replay.sh` with a C++17 compiler and Python 3.10+. It verifies the cut-specific packing, regenerates the census and independently checks each surviving row with Python integers. An existing plaintext census ledger can be passed as an optional argument. See the [proof](PROOF.md).
