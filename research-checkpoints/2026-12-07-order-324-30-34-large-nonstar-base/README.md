# Order 324, degrees 30/34: a large nonstar base is necessary

For the order-324 row with spectrum 0^1, 2^6, 27^68, 36^249 and degrees 30/34, some high component must be the ordinary line graph of a bipartite nonstar base on at least 36 sites. The spectral row remains open.

See [PROOF.md](PROOF.md). Run the replay script with Python 3 and Lean 4.36.0 on PATH. Python checks the necessary weighted component envelope exactly. Lean checks the nonbipartite table, petal word bound and final budget with warnings treated as errors and prints recursive axiom dependencies.
