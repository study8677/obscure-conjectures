# Order 300: no exceptional high component in the 80-high degree-37/38 row

This checkpoint excludes exceptional high components in the remaining row with 80 vertices of degree 38, 220 vertices of degree 37, and positive Laplacian eigenvalues 6, 30 and 40 of multiplicities 5, 61 and 233. **It does not exclude the candidate spectrum:** ordinary components may still occur.

Run `sh replay.sh` with a C++17 compiler and Python 3. The C++ program reproduces the complete 42-case E7 census, including the extension size histogram. Python uses exact rational projection geometry and checks one integer separating form per case. Neither program uses an LP solver. See [the mathematical reduction and coverage](PROOF.md). The E8 argument is analytic and is not checked by this script.
