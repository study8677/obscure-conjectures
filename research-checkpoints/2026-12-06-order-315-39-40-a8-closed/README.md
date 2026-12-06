# Order 315, degrees 39/40, roots 8/30/42: excluded

[Proof](PROOF.md), based on the preceding [ordinary-root reduction](../2026-12-06-order-315-39-40-a8-ordinary/README.md). This closes the last necessary spectrum for order 315. See also the [orders 316–319 and 321 checkpoint](https://github.com/study8677/obscure-conjectures/commit/0ba614d03b796434f464090a4c87c1ac844daa0c). Together with the lower-order checkpoints, this raises the consecutive lower bound to 320. Order 320 and the full problem remain open.

Run `bash replay.sh` (Python 3 standard library only). The script checks the proof's frame and degree inequalities, heavy-mask caps, the surviving bipartite base patterns, and the final two exact budget contradictions against the [recorded certificate](certificates/replay.txt). It does not independently prove the root classification, graph-to-Gram reductions, or gauge lemma, nor is it a Lean verification.
