# Degree 29/30 at order 192: final exact certificate replay

This checkpoint excludes degrees 29 and 30 (112 and 80 vertices)
with positive Laplacian roots 4, 24, 32 of multiplicities 4, 44, 143.
It does not resolve the whole existence problem. The certificate
archive here covers the last previously unpublished intervals,
[20,000,40,000) and [230,000,300,141), of the retained basis ledger.

Run `bash replay.sh` from the full repository checkout. It verifies
every published archive, regenerates all 491,672 raw bases and
checks all directional-cap decisions. It then checks every one
of the 300,141 retained bases in order and rejects any missing,
duplicated or OPEN case. This requires Python 3, a C++17 compiler,
zstd, tar and sha256sum, not a numerical LP solver. You can set
`JOBS=1` to run on a smaller machine. The compact exact certificate
format and proof are in the
[first checkpoint](../2026-12-05-order-192-degree29-first-batches).

The initial compact pass leaves exactly one basis marked OPEN, at
zero-based filtered index 296,689. The replay requires a separate
exact contradiction precisely there and rejects any other OPEN row.

The tail checker uses the same moment and neighborhood constraints
on profiles that survive compatibility with every mandatory basis
row. In basis coordinates, any determinant from replacing two basis
vectors must have absolute coordinate minor at most one, since the
chosen basis maximizes absolute determinant over all rows. The
checker uses this condition, the integral Gram pairing and its
adjacency lower bound as necessary pair conditions. A profile
of squared norm q has at most floor((Sq − sum of squared pairings
against mandatory rows)/q²) extra copies, by taking its directional
second moment in the tight frame of scale S. For each incompatible
pair with extra caps c_i,c_j, no two positive populations can coexist,
so the valid linear inequality c_j x_i+c_i x_j≤c_i c_j is imposed.
The supplied Farkas multipliers certify the resulting contradiction
using exact integers.
