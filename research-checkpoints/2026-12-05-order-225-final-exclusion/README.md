# Order 225: degree 36/37, roots 5/30/39, 104 highs

This excludes the final rank-four spectral row at order 225 for [the question on three distinct nonzero Laplacian eigenvalues](https://arxiv.org/html/2611.21670v1#S8). Together with the earlier exact exclusions and the corrected rank-two replay, no order-225 candidate survives. The unrestricted existence question remains open.

Run `bash replay.sh` with GCC-compatible C++17, Python 3 and standard shell tools. It enumerates the 174215 candidate Gram bases, exactly screens them, and independently checks the compressed certificate for every surviving basis. The verifier does not use numerical optimization.
