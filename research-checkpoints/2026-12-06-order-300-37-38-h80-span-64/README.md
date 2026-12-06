# Order 300: the 80 highs span at most 64 dimensions

The seven abstract rows with a rank-65 high-root span all fail. The key new test is that the squared residual norms, after removing the top direction, must lie in the same rational square class. Exact congruence, half-mask and frame moment checks then exclude every remaining class. This leaves 226 necessary component rows on 18 weight multisets; the full spectrum is still open.

Run `sh replay.sh` with Python 3 to reproduce the [exact certificate](certificates/certificate.json). No floating-point solver is used. See [PROOF.md](PROOF.md).
