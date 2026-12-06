# Order 300: ordinary hosts of weights 21 through 27 are impossible

This partial checkpoint applies to the degree-37/38 candidate spectrum with 80 highs and 220 lows. It rules out pure ordinary hosts of weights 21 through 27 and hosts with attachments of weights 22 or 24; earlier checkpoints already exclude larger hosts. Every remaining host thus has weight at most 20. **The full spectrum is still open.**

Run `sh replay.sh` with Python 3. It regenerates and validates the exact rational bounds in [the certificate](certificates/bounds.json). The scope is the numerical case table and centered-moment bounds in [the mathematical proof](PROOF.md), not a search over all graphs.
