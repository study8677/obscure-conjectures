# Revalidated integer spectra through order 104

This checkpoint extends the [early integral audit through order 87](../2026-12-05-integral-audit-through87) by closing every one of the
27 conservative integral candidate spectra at orders 88–104.
Both corrected enumerators give the same list.

| Exact test | Excluded |
|---|---:|
| Simple-root projector | 18 |
| Rank-two separate moments and determinant square class | 3 |
| Rank-two coupled moments | 4 |
| Rank-two zero support | 1 |
| Rank-three order-99 coupled moments | 1 |

With the [quadratic-spectrum exclusions](../2026-12-05-rank-one-quadratic-closure) and the irreducible-cubic
argument in the [prime-order proof](../2026-12-05-prime-order-obstruction/PROOF.md), the consecutively
revalidated lower bound is now **105 vertices**. This is a lower bound
on the three-positive-eigenvalue problem, not an existence claim at
105 or a restoration of the former 192-vertex bound.

[PROOF.md](PROOF.md) explains each added necessary condition.
`Order99MomentCore.lean` checks the final linear infeasibility
argument for order 99 with warnings as errors and all declarations
audited recursively. Run `bash replay.sh` from a complete checkout
with Lean 4.36.0, Python 3.9+, and C++17 with 128-bit integer support.
The script independently regenerates the integral input list twice,
then replays every attached stage ledger. It does not claim a full
graph formalization or independent Codex approval.
