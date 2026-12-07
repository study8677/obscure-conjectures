# Order 325: one weighted-triangle exclusion

Partial progress on [Khan–Haidar, arXiv:2611.21670](https://arxiv.org/abs/2611.21670).
One component profile in the degree-36/37 row is excluded. See
[the proof and scope](PROOF.md). No graph or whole-row exclusion is claimed.

From this directory in a checkout of the progress branch:

    python3 scripts/check.py
    lean -DwarningAsError=true Certificate.lean

Python uses only the standard library. The verifier reads two earlier
checkpoint certificates for candidate bookkeeping, checks the digests in
[the manifest](manifest.json), decodes the numbered base64/zlib chunks in
order into a JSON tree, recomputes the model rows, and verifies all splits
and 705 exact rational dual witnesses. Lean 4.36.0 checks the arithmetic
threshold, its finite sum bound and the capacity implication; it does not
verify the graph model or the certificate tree.
