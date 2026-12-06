# Order 300: exclusion of the 42/43 candidate spectrum

The marked-host screen excludes weight 18. The remaining shape would put 102 degree-43 vertices in six pure weight-17 hosts, forcing the other 22 degree-43 vertices to have average mixed degree at least 36. The resulting mixed cut exceeds its spectral upper bound. Thus the **42/43 candidate spectrum is impossible**. The separate 37/38 spectrum at order 300 is not addressed here.

Run `sh replay.sh` with Python 3 and a C++17 compiler to reproduce the exact arithmetic and finite graph [certificate](certificates/replay.txt). See [PROOF.md](PROOF.md) for the mathematical proof and search scope.
