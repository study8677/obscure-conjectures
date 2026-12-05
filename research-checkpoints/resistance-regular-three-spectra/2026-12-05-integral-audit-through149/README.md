# Exact exclusion at orders 147–149

The two corrected enumerators produce 12 integral possibilities
at order 147, three at 148, and none at 149.
The [coverage proof](PROOF.md) explains how every case in
CASES.tsv is excluded. The largest ledger replays all 343,392
rank-five Gram bases at order 147.

Run **bash replay.sh** from a complete checkout with C++17,
Python 3.9+ and SymPy, zstd, and standard shell tools. The script
checks each archive chunk, regenerates exact basis streams,
and replays all independent integer and rational checks.
It does not invoke a numerical solver. Raw Gram streams are
regenerated rather than shipped in the certificate archive.

Combined with the [audit through order 146](../2026-12-05-integral-audit-order144-complete)
and [quadratic-spectrum closure](../2026-12-05-rank-one-quadratic-closure),
this gives a consecutive lower bound of **150 vertices** for
the three-positive-eigenvalue problem. It is not an unrestricted
nonexistence or existence result, a Lean formalization, or
independent Codex review.
