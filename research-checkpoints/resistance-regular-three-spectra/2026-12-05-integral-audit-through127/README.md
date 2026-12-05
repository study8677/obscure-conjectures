# Revalidated integer spectra through order 127

The conservative exact enumerators agree on the attached roster
for orders 126–127. Following the rank-one and rank-two screens,
three order-126 cases remain, all excluded by the
[exact projector certificates](PROOF.md).

| Degrees and rank | Admissible bases | Checked |
|---|---:|---|
| 18/19, rank three | 101 | 92 projection, 9 rational |
| 25/26, rank three | 28 | 24 projection, 4 rational |
| 18/19, rank four | 2,085 | 374 integer moment, 1,711 projection or rational |

Combined with the [earlier integral audit](../2026-12-05-integral-audit-through125)
and the [quadratic-spectrum repair](../2026-12-05-rank-one-quadratic-closure),
this revalidates a consecutive lower bound of **128 vertices** in
the three-positive-eigenvalue problem. It does not assert existence
at 128 or restore the former 192 bound.

Run `bash replay.sh` from the checkout with Python 3.9+, a C++17
compiler supporting 128-bit integers, zstd, and standard shell
utilities. It checks both arithmetic enumerations, every preceding
rank-one and rank-two decision, and all three final exact ledgers.
No numerical solver is used in replay. This is not a complete
Lean formalization.
