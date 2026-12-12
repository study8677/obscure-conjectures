# Four-statistic equidistribution for 23-1-4 and 110 avoidance

We prove [Beaton–Britt, arXiv:2612.16039v1, Conjecture 1.4](https://arxiv.org/abs/2612.16039v1), originally Lin–Fu Conjecture 4.2. For every size (n), the following joint distributions agree:

- On permutations avoiding (23\text{-}1\text{-}4): number of right-to-left minima, left-to-right minima, right-to-left maxima, and ascents.
- On inversion sequences avoiding (110): number of zeros, maximal positions, right-to-left minima, and repeated entries.

Only the first two positions of the permutation pattern are required to be adjacent. The inversion pattern has two equal entries followed by a strictly smaller one; right-to-left minima are strict. Repetition means length minus the number of distinct values. Maximal positions are the positions (i) with (e_i=i-1) using one-based indices. The proof gives a refinement retaining the left-minimum values and ascent-top values as sets, and does not assert the original bijection gives a pointwise match for the fourth statistic.

- [Self-contained proof](PROOF.md), including the structural bijections used by the proof.
- [Lean entry point](OriginalConjecture.lean): `four_statistics_equidistributed`, exact membership and uniqueness for both enumerations. [JointDistribution.lean](JointDistribution.lean) proves the all-size conditional distribution refined by the exact Callan leaf and right-path lists.
- [Verification script](verify.sh), using Lean 4.36.0, warnings as errors, no Mathlib. [Audit.lean](Audit.lean) checks every declaration in every proof module recursively against the standard axiom whitelist. The [clean audit output](certificates/lean-axiom-audit.txt) lists the module counts.
- [Independent finite census](scripts/refined_sets.cpp): directly enumerates both original avoidance classes and compares the full multiplicity tables of the refined signatures for sizes 1–13; exact output is in [the census certificate](certificates/refined-census-n1-n13.txt).
- [Switch replay](scripts/switch_identity.py): exact integer weighted replay for all prescribed nonempty leaf sets containing (n) through size 12; separately enumerates actual avoiding permutations and their Callan trees to compare the literal signatures through size 8. See the [replay output](certificates/switch-n1-n12.txt).

Run `./verify.sh` with the pinned Lean installed; pass an absolute path to `lean` if needed. To reproduce the independent C++ census as well, run `CHECK_13=1 ./verify.sh` (C++20, longer runtime and more memory). The finite scripts are cross-checks, not a bound on the theorem.

Independent Codex CLI review is pending; see [review status](codex_review.md).
