# Structural-first exact census at cut 1960

Partial result. Of 4,753,605,038 moment-eligible histogram pairs, 3,886,221,988 are excluded by structure before either lattice or edge screening. Of the others, 14,550 survive the lattice test and 14,550 also survive the degree-type edge bounds. This checkpoint alone does not settle cut 1960.

Run `./replay.sh` with a C++17 compiler and Python 3.10+. It verifies the cut-specific packing, regenerates the census and independently checks each surviving row with Python integers. An existing plaintext census ledger can be passed as an optional argument. See the [proof](PROOF.md).
