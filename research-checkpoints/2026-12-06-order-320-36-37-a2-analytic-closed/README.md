# The degree-36/37 least-root-two spectrum at order 320 is excluded

[Self-contained proof](PROOF.md). The proof uses an integral Laplacian frame, a positive dependence among six high vertices, and incompatible bounds for any low vertex.

Run `bash replay.sh` with Python 3 and a C++17 compiler. The replay independently enumerates the possible six-vector Gram matrices, checks their degree-two structure, and checks the sharp low-pairing bound with a separate integer enumeration. See [expected transcript](certificates/replay.txt).

This is a research checkpoint. The remaining order-320 spectra are not excluded here, and Lean and independent Codex review are not claimed.
