# Order 300, degree 37/38: no pure weight-14 host in H80

Conditional progress on [arXiv:2611.21670v1, §8](https://arxiv.org/abs/2611.21670v1), not a resolution of the overall question or of the spectrum. See the [proof](PROOF.md).

Run `bash replay.sh verify` with a C++20 compiler and Python 3. The C++ program enumerates full-graph orbits through seven vertices; the Python program adds all one-vertex extensions at eight, checks exact rational residual feasibility and the signature codegree screens, and filters the provided roster. Results are compared against the [certificate](certificates/certificate.json). The checker does not derive the analytic reductions or the prior roster.
