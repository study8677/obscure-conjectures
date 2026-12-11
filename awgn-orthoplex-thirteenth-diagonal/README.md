# AWGN orthoplex conjecture: thirteenth diagonal

On the thirteenth diagonal n=k+13, for each fixed integer k≥3, the optimum ordered soft energy tends to 4k(k−1). The published error transfer then identifies the same limit for the normalized exact ML error. This is not the unrestricted conjecture. The package has passed strict Lean verification using source-matched dependencies; independent Codex CLI review is pending. No release or Zenodo update is claimed.

- [Independent review status](REVIEW_STATUS.md)
- [Original statement and paper interface](SOURCE.md)
- [Proof](PROOF.md)
- [Fixture scope](certificates/README.md)

Use the pinned Lean 4.36.0 toolchain:

    python3 scripts/verify_lean.py
    bash scripts/verify_fixtures.sh
