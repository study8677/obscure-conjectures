# The remaining order-204 spectrum is excluded

The last degree-21/22 candidate requires at least 66 high vertices
with exactly ten low neighbors. The [local certificates](certificates/ORDINARY.txt)
and prior exclusions put these vertices in disjoint weight-12 generalized-line
hosts, each with at most eight such vertices. A Rayleigh quotient
argument permits at most seven hosts, hence at most 56 such vertices.
See [PROOF.md](PROOF.md) and [global certificate](certificates/GLOBAL.json).

Run `bash replay.sh` with Python 3 and C++17. This proves an
order-specific exclusion, not the general conjecture. Orders 205–207
were already excluded; the consecutive lower bound is now 208.
