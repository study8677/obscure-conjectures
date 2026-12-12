# AWGN orthoplex conjecture: fifteenth diagonal

For every fixed integer k≥3 on n=k+15, this package proves that the optimum ordered Gaussian soft-packing energy tends to 4k(k−1). Applying the published error transfer gives the same limit for the normalized exact optimum ML error. It does not assert the unrestricted conjecture.

- [Original statement and interface](SOURCE.md)
- [Mathematical proof](PROOF.md)
- [Verification record](VERIFICATION.md)
- [Independent review status](REVIEW_STATUS.md)
- [Fixture scope](certificates/README.md)

Using Lean 4.36.0:

    python3 scripts/verify_lean.py
    bash scripts/verify_fixtures.sh
