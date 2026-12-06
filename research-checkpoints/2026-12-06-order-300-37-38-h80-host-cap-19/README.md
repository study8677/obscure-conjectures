# Order 300: ordinary host weight 20 is impossible in the 80-high degree-37/38 row

This checkpoint removes weight 20 for both pure and attached hosts, leaving host weights at most 19. It combines a rational Gram bound with two exact binary character-sum bounds. The conjecture and this spectrum both remain open.

Run `sh replay.sh` with Python 3 to check the rational Gram comparison, the port table and the binary-code coefficients against the included [certificate](certificates/bounds.json). See [the proof](PROOF.md) for the graph-to-code reductions and the exact scope.
