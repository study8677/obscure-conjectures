# Order 320: degree 36/37, least root 4, 276 highs excluded (9 remain)

[Proof](PROOF.md). Run bash replay.sh with C++17 and Python 3. It regenerates the full basis stream, runs the exact scalar and modular filters, independently replays the supplied integer certificates for every residual basis, and matches the [reference transcript](certificates/replay.txt). Neither SciPy nor a numerical optimizer is needed for replay.
