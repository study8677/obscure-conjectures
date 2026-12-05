# Arithmetic spectrum audit at orders 199–203

Both independent integral enumerators give the same exact roster:
the spectrum counts for orders 199, 200, 201, 202, 203 are
**0, 15, 0, 0, 0**, respectively. The earlier
[quadratic closure](../2026-12-05-rank-one-quadratic-closure/)
covers every order in this range. Thus orders 199, 201, 202 and
203 are impossible. The exact rank-one and rank-two screens below
reduce the 15 order-200 candidates to five, which remain open.
This does not by itself claim a consecutive lower bound or
close order 198.

The [exact roster](certificates/INTEGRAL_ROSTER.txt) is reproduced
by `bash replay.sh` with C++17, Python 3 and standard shell tools.
Both enumerators apply the previously documented necessary
conditions using integer arithmetic.

For order 200 the [rank-one screen](../2026-12-05-integral-audit-through87/)
excludes six candidates, and the [rank-two lattice sieve](../2026-12-05-integral-audit-through104/)
excludes four more. The five exact retained parameter rows are in
`certificates/200-zero.txt`; the intermediate ledgers are also replayed.
