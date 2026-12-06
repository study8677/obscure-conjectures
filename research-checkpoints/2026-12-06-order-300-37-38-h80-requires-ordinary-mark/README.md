# Order 300: the 80-high degree-37/38 row requires an ordinary marked high

We exclude the scenario that all 80 highs are attachment roots. Thus the earlier list of 29 ordinary marked-edge modes is now exhaustive for at least one high in any realizing graph. This does not exclude individual attached highs or either remaining spectrum.

Run `sh replay.sh` with a C++17 compiler and Python 3. C++ enumerates the finite center Gram models and exact lattice/PSD tests. Python independently checks the residual-Gram obstruction in each of the eight matrices that pass the lattice test. See [the reduction](PROOF.md) and [the certificate log](certificates/exact.txt).
