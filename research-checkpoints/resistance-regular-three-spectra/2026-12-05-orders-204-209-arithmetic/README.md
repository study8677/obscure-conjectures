# Exact spectrum screening at orders 204–209

Two independent enumerators agree on the [necessary spectrum
roster](certificates/ROSTER.txt), with 6, 0, 6, 2, 10 and 0
candidates by order. At order 206 the six candidates are all
quadratic. The [rank-one quadratic projector
criterion](../2026-12-05-rank-one-quadratic-closure/) excludes
all six through nonsquare diagonal products.

The earlier integer rank-one and rank-two screens reduce order
204 to three candidates, retain both candidates at 207, and
reduce 208 to just two candidates. See the [exact retained
roster](certificates/zero.txt). Thus orders 205, 206 and 209
are impossible; 204, 207 and 208 are not closed.

Run `bash replay.sh` in a full checkout with C++17, Python 3
and standard shell tools. No optimizer is used.
