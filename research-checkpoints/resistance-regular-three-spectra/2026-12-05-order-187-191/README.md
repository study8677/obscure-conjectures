# Order 187: finite exclusion completed

The last order-187 spectrum is now excluded. See
[the closing proof](ORDER_187_CLOSED.md). Run
`python3 verify_no_order187.py | diff -u NO_ORDER187_CERT.json -`
to replay the exact histogram and rational packing certificate.
The proof depends on the preceding E6, E7, E8 and ordinary-line
checkpoints. This is only a finite-order result, not a solution
to the unrestricted conjecture or a formal release.

The same checkpoint excludes orders 188–191. The two exact spectral
screens have no surviving candidate at 188 or 191. The candidates
at 189 and 190 are excluded by four simple-projector tests, rank
certificates, and the [rank-one analytic argument](ORDER_189_RANK_ONE.md).
At 187 the only other spectrum has a rank-two certificate. Run
`bash replay.sh` to reproduce both spectral screens, the rational
packing, and the integer rank certificates. It needs a C++17
compiler, Bash, Python 3 and SymPy and reuses the scripts from the
180–186 checkpoint. The two analytic arguments are in Markdown,
not formalized by the replay. The contiguous lower bound is
therefore 192, building on the previously excluded orders below 187.
