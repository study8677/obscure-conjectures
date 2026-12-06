# Order 300, degree 37/38: no weight-15 host in H80

A conditional exclusion for the three-nonzero-Laplacian-eigenvalues question of [arXiv:2611.21670v1, §8](https://arxiv.org/abs/2611.21670v1), not a resolution of the question or the spectrum. See [the proof](PROOF.md).

Run `bash replay.sh verify` with a C++20 compiler and Python 3. The C++ program generates all full-neighborhood graph orbits for 4–7 full lows. The standard-library Python program checks exact rational residual feasibility and codegree constraints for the required number of middle signatures, filters the supplied previous roster, and compares the result to [the certificate](certificates/certificate.json). The proof's analytic reductions and the earlier roster derivation are not inferred by the replay.
