# Order 315, degrees 39/40, least root 8: another 2,048 bases excluded
Run **bash replay.sh** with Python 3, a C++17 compiler and standard Unix tools. It checks positions 1,537 through 3,584 in the ordered modular survivors. See [proof and scope](PROOF.md).

Optionally pass a previously regenerated survivor stream by absolute path to skip C++ enumeration. The replay still checks its full SHA-256 against the original before using it.
