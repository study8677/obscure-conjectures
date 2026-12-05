# Order 200 excluded: the final rank-four spectrum

The spectrum \(0^1,6^4,20^{35},30^{160}\) with degrees 27 and
28 cannot occur. The exact basis generator produces 15,952 rows.
The projection-cap verifier leaves 13,637. All of these have
checked integer certificates, including the final two support
cases. [PROOF.md](PROOF.md) explains the basis completeness,
the symmetry-reduced support checks and the last isolation step.

Run `bash replay.sh` with C++17, Python 3, zstd and standard
shell tools from a full checkout. Replay regenerates the Gram
stream and verifies the exact certificates. No numerical solver
is used by the verifier. The chunked archives hold the full
certificate witnesses in lossless compact form.

Together with the other [order-200 exclusions](../2026-12-05-orders-199-203-arithmetic/)
and the [consecutive exclusion through order 199](../2026-12-05-order-198-rank-six-last-one-low/),
this proves that a connected nonregular resistance-regular graph
with exactly three distinct positive Laplacian eigenvalues,
if one exists, has **at least 204 vertices**: orders 201–203
were independently excluded in the arithmetic checkpoint.
The general existence question remains open.
