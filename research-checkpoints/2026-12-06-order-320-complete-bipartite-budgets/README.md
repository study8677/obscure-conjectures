# Exact component exclusions for four order-320 spectra

[Proof](PROOF.md) and [replay ledger](certificates/replay.txt). The mask-and-deficit bound excludes 62 spectrum-and-complete-base combinations, including the pure degree pairs (5,9) and (5,11) for degree 37/38. The ledger does not claim every individual exclusion is new, and all four spectra remain open.

Run bash replay.sh with Python 3. It regenerates the entire ledger using exact rational arithmetic.
