# Pairwise low-vector compatibility leaves one mixed packing

[Proof](PROOF.md). Six matching-size branches are excluded
with 21 exact rational leaves in their branch trees.
Five of the six prior mixed profiles are gone. The sixth,
4 S13 + 2 C5 + 1 C6, survives only with zero C5-pair edges.
This is not a full order-325 spectral result.

Run `python3 scripts/check.py` in the umbrella repository.
The checker reconstructs the prior batch from published
witness keys, regenerates the exact pair conflicts, and
replays all branches and leaves. It does not reverify the
earlier witnesses. In Lean 4.36.0,
`lean -DwarningAsError=true Certificate.lean` checks scalar
branch arithmetic only.
