# Structural-first exact census at cut 1958

Partial result. Of 7,355,902,519 moment-eligible histogram pairs, 6,234,501,223 are excluded by structure before either lattice or edge screening. Of the others, 5,792 survive lattice screening and 5,792 also survive the degree-type edge bounds. A rank-saturation argument also excludes the scoped q=14,g=61 packing. This checkpoint alone does not settle cut 1958.

Run `./replay.sh` with a C++17 compiler and Python 3.10+. It verifies the integer packing and rank-saturation arithmetic, regenerates the census, and independently checks each surviving row. An existing plaintext ledger is optional. See the [proof](PROOF.md).
