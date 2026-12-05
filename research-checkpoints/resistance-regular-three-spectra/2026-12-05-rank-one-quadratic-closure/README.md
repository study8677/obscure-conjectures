# Excluding the newly admitted quadratic spectra through order 203

After [repairing the smaller-root projector sign](../2026-12-05-quadratic-projector-correction),
the two corrected enumerators produce the same 226 quadratic-type
spectra on orders 3 through 203. Every one has multiplicity one
at its integral root. An additional rank-one projector test
excludes all 226:

| Test | Candidates excluded |
|---|---:|
| Diagonal product is not a square | 205 |
| No sign counts and local neighbor patterns | 14 |
| Bottom-to-middle edge capacity | 1 |
| Bottom/top pairs cannot have a common neighbor | 6 |

[Proof](PROOF.md) explains the necessary constraints.
`RankOneSeparator.lean` checks the supporting eigenvector
inequalities and common-neighbor contradiction, with 14
locally generated declarations audited recursively. It does
not formalize full graph spectra.

Run `bash replay.sh` with C++17, Python 3.8+, and Lean 4.36.0.
It independently enumerates the corrected quadratic spectra before
order 192 by both methods, combines them with the corrected
192–203 list, and checks every row of the exclusion ledger. The
192–203 enumeration itself can be replayed from the correction
checkpoint. This can take several minutes or longer. This
checkpoint excludes quadratic spectra only; it is not a
consecutive lower-bound claim or a closure of any integral case.
