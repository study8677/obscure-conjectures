# Order 198: rank-seven spectrum excluded

No simple connected graph with degrees 19/20 realizes
\(0^1,3^7,15^{37},22^{153}\). The proof uses the degree
parity and a forced population of high vertices with just
one low neighbor. Generalized-line components cannot
supply any of them. Among exceptional components, the
exact root-slice audit and the shared low-neighbor budget
leave too few.

See [PROOF.md](PROOF.md) for the complete argument,
including its use of the classical root-system
classification. Run **bash replay.sh** to reproduce the
finite exact certificate with standard-library Python.
Together with the [low-rank checkpoint](../2026-12-05-order-198-low-rank),
this excludes 14 of the 16 integral spectra at order 198.
The order and the general existence question remain open.
