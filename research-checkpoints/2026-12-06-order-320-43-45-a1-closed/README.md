# Order 320: degree 43/45, roots 1/40/48, 146 highs excluded (5 remain)

[Proof](PROOF.md) and [exact census transcript](certificates/replay.txt). Run bash replay.sh with C++17. It exhausts all 28 first-entry slices of the at-most-one-high maximum-volume basis, regenerates 466,502 basis rows, and verifies exact scalar contradictions with zero survivors. It does not use a floating-point optimizer.
