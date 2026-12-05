# Order 198: rank-four spectrum excluded

The degree-28/31 spectrum \(0^1,3^4,24^{29},33^{164}\)
is impossible. The [argument](PROOF.md) tightens the
minimum Gram products, then covers all 20,355 basis
rows with exact projection and frame certificates.

Run **bash replay.sh** from a full checkout with C++17,
Python 3.9+ and zstd. It regenerates the full basis
stream and replays the certified inequalities without
numerical solving. Together with the
[low-rank](../2026-12-05-order-198-low-rank) and
[rank-seven](../2026-12-05-order-198-rank-seven-closed)
proofs, this leaves only the rank-six spectrum at
order 198. The order itself remains open.
