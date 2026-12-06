# Order 320: 13/14 excluded (12 candidate spectra remain)

[Proof](PROOF.md). Run `bash replay.sh` with Python 3 and a C++17 compiler. It checks exact projector arithmetic and all ordinary modes, generates E6/E7 root directions, and performs two exact subset searches against the [transcript](certificates/replay.txt). The shared root generator and both search programs are included. This is a finite exclusion, not a Lean proof of the full problem.
