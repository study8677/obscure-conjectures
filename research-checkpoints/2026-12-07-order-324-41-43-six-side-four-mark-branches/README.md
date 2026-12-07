# Order 324, degree 41/43: four-mark gauge branches

A full four-mark gauge either has zero alternating sum, or allows a one-dimensional extension of the incidence projection. Exact arithmetic cuts and integer dual certificates reduce the six-side family from 1,923 to 1,008 parity-tagged profiles: 1,005 at level ten and three at level eleven. The family and spectral row are still open.

From the repository root, with Python 3 and g++ for the prior replay:

    PYTHONDONTWRITEBYTECODE=1 python3 research-checkpoints/2026-12-07-order-324-41-43-six-side-four-mark-branches/scripts/check.py

The Python verifier checks 15 direct and 2,982 branch duals using exact rationals. See [proof](PROOF.md), [census](certificates/census.json), and [replay output](certificates/python.txt). The Base64 parts contain one compressed JSON array of branch certificates; the verifier checks its decoded SHA-256.
