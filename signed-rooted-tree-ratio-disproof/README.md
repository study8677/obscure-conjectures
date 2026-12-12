# A counterexample to global monotonicity of signed rooted-tree ratios

The consecutive ratios of signed rooted-tree class counts are not increasing. The first decrease is (3) to (7/3), from counts (1,3,7) at orders (2,3,4). This answers the **joint** monotonicity question in [arXiv:2612.15972v1, Question 1.1](https://arxiv.org/html/2612.15972v1#S1) negatively. It does not settle global monotonicity for the forest sequence on its own, nor alter the proven bound of (4) or eventual monotonicity.

- [DISPROOF.md](DISPROOF.md) gives a direct class count and derives the counting recurrences.
- [Ratios.lean](Ratios.lean) checks the exact prefix through order 10 and three decreases. [Signatures.lean](Signatures.lean) separately enumerates canonical two-color signatures through order 4 and verifies the first decrease.
- [scripts/enumerate.py](scripts/enumerate.py) independently enumerates nested class signatures and forest multisets through order 10. It does not test eventual behavior.

Run `bash scripts/check.sh` in this directory with the pinned Lean 4.36.0 toolchain and Python 3.
