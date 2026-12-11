# AWGN orthoplex conjecture: fourteenth diagonal

For every fixed integer k≥3 on n=k+14, the optimum ordered Gaussian soft-packing energy tends to 4k(k−1). The paper's published transfer gives the same normalized exact ML-error limit. This does not claim the unrestricted conjecture.

- [Original statement and interface](SOURCE.md)
- [Mathematical proof](PROOF.md)
- [Lean source manifest](LEAN_MODULES.txt)
- [Independent review status](REVIEW_STATUS.md)
- [Fixture scope](certificates/README.md)

From this directory, with the pinned Lean 4.36.0 toolchain:

    python3 scripts/verify_lean.py
    bash scripts/verify_fixtures.sh

The Lean build compiles each project source without Mathlib into an empty output directory and recursively audits its axioms.
