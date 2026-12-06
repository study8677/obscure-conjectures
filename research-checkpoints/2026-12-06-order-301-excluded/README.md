# Order 301 excluded

The two independent spectral screens agree on one necessary row, then the [projector proof](PROOF.md) excludes it by parity. The consecutive lower bound in the §8 existence question is now at least 302. This is a finite restriction, not a resolution of the existence question. See also the [order-300 closure ledger](ORDER300.md).

Run `bash replay.sh` with Python 3 and a C++17 compiler. The two C++ programs independently regenerate the spectral roster; Python verifies the exact contradiction margins against the [certificate](certificates/certificate.json). The graph identities and completeness conditions underlying the enumerations are explained in the proof and its referenced prerequisites.
