# AWGN orthoplex conjecture: sixteenth diagonal

For every integer $k\ge3$, at $n=k+16$ and $M=n+k$, the optimum ordered spherical exponential energy tends to $4k(k-1)$. The corollary for exact normalized ML error uses the original paper's already-proved transfer estimate (34). This is one diagonal, **not** a solution on the entire conjectured range.

- [Proof](PROOF.md)
- [Original statement and scope](SOURCE.md)
- [Lean theorem](lean/AWGNGeneralSixteenthComplete.lean)
- [Audit and reproducibility](VERIFICATION.md)
- [Independent review status](REVIEW_STATUS.md)

Use the pinned Lean version in `lean-toolchain` and run `python3 scripts/verify_lean.py`. The cold Lean replay builds thousands of source modules; the fixture replay is separate and much faster. Run `bash scripts/verify_fixtures.sh` for the standalone finite checks; their exact scope is documented in [certificates](certificates/README.md).

The key Lean modules are readable directly under `lean/`. The full standalone source closure is stored losslessly under `sources/`. The verifier checks every archive piece, materializes the sources without network access, and checks that the directly visible copies match. To inspect every source without compiling, run `python3 scripts/unpack_sources.py path-to-an-empty-directory`.
