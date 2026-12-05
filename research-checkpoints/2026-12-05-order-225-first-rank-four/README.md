# Order 225: a rank-four spectral row excluded

For the [three-positive-root existence question](https://arxiv.org/html/2611.21670v1#S8), this checkpoint rules out the degree pair 27/28 with positive Laplacian roots 5, 21 and 30 of multiplicities 4, 56 and 164. It does not rule out every order-225 case.

Run `bash replay.sh` from this directory, with a C++17 compiler, Python 3, and standard shell tools. The replay enumerates every candidate maximum-volume Gram basis, regenerates the exact screening results, and checks the remaining basis certificates without SciPy or floating-point optimization. The square-root estimates in the C++ enumerator are corrected to exact integer square roots before use. The XZ proof stream is stored in ordered chunks for transport.
