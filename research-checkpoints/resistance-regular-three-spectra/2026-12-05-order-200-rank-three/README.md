# Order 200: degree-27/28 rank-three spectrum excluded

For the spectrum \(0^1,6^3,20^{43},30^{153}\), the exact basis
enumeration gives 334 rows; capped projections exclude 129. All
205 remaining rows have checked certificates. In the hardest case
the certificates reduce the high profiles to four pairwise
product-minus-three classes. These would need at least 164 distinct
low neighbors, but only 132 low vertices exist.

See [PROOF.md](PROOF.md) for the rank-three reduction and the
neighbor-budget contradiction. Run `bash replay.sh` in a full
checkout with C++17, Python 3, zstd, and standard shell tools.
Certificate verification uses no numerical solver.

This leaves one necessary order-200 spectrum: the rank-four
degree-27/28 spectrum. Order 200 itself remains open.
