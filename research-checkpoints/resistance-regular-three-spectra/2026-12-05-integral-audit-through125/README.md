# Revalidated integer spectra through order 125

The two conservative integral enumerators agree on 27 candidates
in orders 112–125. Earlier rank-one and rank-two tests exclude
23; the remaining four are all at order 112. Their exact
[projection and compatibility certificates](PROOF.md) close all
four cases. The one rank-four basis retained by the initial
certificate search is excluded by checking all three possible
maximal compatibility supports.

Combined with the [integral audit through order 111](../2026-12-05-integral-audit-through111)
and the [quadratic-spectrum exclusions](../2026-12-05-rank-one-quadratic-closure),
this revalidates a continuous lower bound of **126 vertices** in
the three-positive-eigenvalue problem. This does not claim a graph
exists at 126 or restore the earlier estimate of 192.

Run `bash replay.sh` with Python 3.9+, C++17 with 128-bit integer
support, and a complete checkout. It regenerates the arithmetic
input, replays the early rank-one and rank-two checks, and verifies
every exact case ledger. It does not use a numerical solver or
claim full Lean formalization.
