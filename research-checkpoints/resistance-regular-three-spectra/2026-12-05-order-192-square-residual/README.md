# Order 192: square residual for the degree 17/18, multiplicity-five case

Research checkpoint only. For the stated spectrum, if the degree-17 vertices
have at least three distinct Gram rows, the planar residual has exactly two
occupied adjacent diagonal types, with equal populations from 12 to 16. This
does not exclude the spectrum or the case with at most two low types.

See [derivation](DERIVATION.md). Run `python3 scripts/replay.py` from this
directory to reconstruct and compare the [integer certificate](certificates/exact.json)
(standard library only). The script checks the exact anchor-dot lists, the
rectangular triangle bounds, and the 20 labeled population patterns under the
proved necessary conditions; it does not enumerate graphs or replace the derivation.
