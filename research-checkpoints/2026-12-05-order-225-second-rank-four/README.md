# Order 225: degree 27/28, roots 6/20/30, 99 highs

The 99-high rank-four row is excluded for the [three-positive-root existence question](https://arxiv.org/html/2611.21670v1#S8). The positive roots 6, 20 and 30 have multiplicities 4, 45 and 175 in this row. This is not a closure of every case at order 225.

Run `bash replay.sh` with a C++17 compiler, Python 3 and standard shell tools. The replay regenerates all qualifying Gram bases and the exact modular screens, then verifies the certificate for every surviving basis. The XZ stream is stored as ordered chunks; verification does not use SciPy.
