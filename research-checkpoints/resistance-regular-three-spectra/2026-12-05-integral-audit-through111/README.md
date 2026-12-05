# Revalidated integer spectra through order 111

Both corrected exact spectral enumerators give eight integral
candidates in orders 108–111. Five are excluded by the earlier
rank-one test. The remaining three, all at order 108, are
excluded by the [rank-three and rank-four basis certificates](PROOF.md).

The rank-four case has 2,099 admissible bases: 420 fail an
integer moment test, 318 fail a projection inequality, and
1,361 have checked rational Farkas certificates. The two
rank-three cases close with their exact finite moment ledgers.

Together with the [earlier integral audit through 107](../2026-12-05-integral-audit-through107), the
[quadratic-spectrum exclusions](../2026-12-05-rank-one-quadratic-closure), and the irreducible-cubic
argument, this revalidates a consecutive lower bound of
**112 vertices** in the three-positive-eigenvalue problem.
It neither claims existence at 112 nor restores the former 192 bound.

Run `bash replay.sh` from this checkout with C++17 supporting 128-bit
integers, Python 3.9+, zstd, and standard shell utilities. The script
regenerates the enumerations, replays every basis outcome, and
checks every projection and rational certificate without a
numerical solver. This is not a full Lean formalization.
