# Order 320, 36/37 least root 2: first 879 cases in a canonical slice excluded

[Proof](PROOF.md) and [transcript](certificates/replay.txt). Run bash replay.sh with C++17 and Python 3. It regenerates the first 879 raw cases in the specified slice, applies exact scalar and modular filters, and independently verifies 512 supplied integer witnesses, leaving none in this prefix. XZ witnesses are stored in ordered parts. The full spectrum is still open.
